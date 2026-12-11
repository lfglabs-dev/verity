import VeritySolidCore.Direct.Relations
import VeritySolidCore.Direct.ModelSteps
import VeritySolidCore.Core.StorageSteps
import Verity.Core.Model.PhysicalMemory

/-!
# Direct judgments: model slices against SolidCore terms

The imported model is in let-normal form: every operand is computed by a *prelude* of
statements (`letVar`, scratch `mstore`, the `ite` of a checked operation) and then read by a
pure expression. SolidCore's core language keeps expression trees. The judgments therefore
relate a model pair `(pre, e)` to one SolidCore expression `ce`, and a model statement list
to one SolidCore statement (or list).

* `DScope`: what is in scope — model bindings linked to SolidCore locals (with a width),
  SolidCore storage pointers, and model bindings fixed to a constant (an ERC-7201 root).
* `SRel`: the direct state relation between a model `DenoteState` and a SolidCore `Runtime`:
  storage slot by slot, the linked locals, the pointers, the constants, the transaction
  environment (fixed from the entry state `d0`) and the error table.
* `ExprOK`: from related states, either the prelude continues, the states stay related and
  the model value is SolidCore's value (in range of the width), or (unless `nr`, "never
  reverts") both revert with related data.
* `SlotOK`: a model slot computation against a SolidCore pointer path, resolving to the
  same slot and the SolidCore layout at it.
* `StmtOK` / `StmtListOK`: related outcomes (`OutRel`): continue/normal with related states
  and unchanged SolidCore locals (only when `ft`, "may fall through"), return with the same
  words, revert with related data.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core

abbrev MStmt := Compiler.CompilationModel.Stmt
abbrev MExpr := Compiler.CompilationModel.Expr
abbrev CStmt := SolidCore.Solidity.Source.Stmt
abbrev CExpr := SolidCore.Solidity.Source.Expr

/-- The fixed data of one function: both semantics' parameters. -/
structure DCtx where
  oracle : DenoteOracle
  fields : List Field
  errs : List ErrorDef
  P : Contract
  ctx : Context
  table : FunctionTable
  /-- SolidCore's immutables at entry (constant during the call) -/
  imm0 : ImmutableMap := {}
  /-- the immutables the function reads, with their widths -/
  imms : List (String × Nat) := []
  /-- the model's event declarations -/
  evs : List EventDef := []
  /-- SolidCore's log series at entry -/
  ev0 : List Event := []
  /-- whether the function relies on `block.timestamp` -/
  usesTime : Bool := false
  /-- whether all storage slots are assumed to hold canonical `bool`s (`< 256`) -/
  cleanBoolSlots : Bool := false

/-- Explicit physical storage precondition: every slot holds a canonical `< 256` word (satisfied
    by zero-initialized EVM storage and any bool-only contract state). -/
def CleanBoolSlots (world : Verity.ContractState) : Prop :=
  ∀ s : Nat, s < 2 ^ 256 → (world.storageWords (.slot s)).val < 256

/-- Explicit physical storage precondition for a constant dynamic-array length slot `s`:
    its length is `< 2 ^ 64` (physically unreachable via SSTORE on EVM) and no mapping slot or
    `< 2 ^ 64`-offset dynamic-array element slot collides with `s`. -/
def SmallArraySlot (world : Verity.ContractState) (s : Nat) : Prop :=
  (world.storageWords (.slot s)).val < 2 ^ 64 ∧
  (∀ k r, k < 2 ^ 256 → r < 2 ^ 256 → mappingStorageSlot r k ≠ s) ∧
  (∀ base off, base < 2 ^ 256 → off < 2 ^ 64 → dynamicArrayStorageSlot base off ≠ s)

/-- 32-byte `keccak256` in scratch memory `[0, 32)` agrees with SolidCore's `dynamicArrayDataSlot`. -/
def ArrayKeccakAgrees (oracle : DenoteOracle) : Prop :=
  ∀ (mem : Nat → Verity.Core.Uint256) (base : Nat), base < 2 ^ 256 →
    (mem 0).val = base →
    oracle.keccakMemorySlice mem 0 32 = dynamicArrayDataSlot base

/-- A model binding (parameter or local) linked to a SolidCore local holding the same word,
    below `2 ^ bits` (tagged as `Value.fixedBytes 32` when `fb32` is set). -/
structure LocalLink where
  m : String
  c : String
  bits : Nat
  fb32 : Bool := false
  deriving Repr, DecidableEq

/-- The SolidCore value a linked local holds for model word `w`. -/
def LocalLink.val (l : LocalLink) (w : Nat) : Value :=
  if l.fb32 then Value.fixedBytes 32 w else Value.word w

/-- A SolidCore storage pointer local bound to a slot: a constant (`src = none`), or the
    value of a model binding (`src = some m`, a pointer returned by an internal call). -/
structure PtrLink where
  c : String
  slot : Nat
  layout : StorageLayout
  src : Option String := none
  deriving Repr

/-- The slot a pointer link denotes in a model state: the constant `slot`, or the model binding
    `m` plus the word offset `slot` (a struct member of the pointed-to struct). -/
def PtrLink.slotAt (p : PtrLink) (d : DenoteState) : Nat :=
  match p.src with
  | none => p.slot
  | some m => if p.slot = 0 then lookupValue d.bindings m
      else (lookupValue d.bindings m + p.slot) % 2 ^ 256

/-- A transaction-environment word a SolidCore local may hold. -/
inductive EnvW where
  | sender
  | self
  /-- a constant word (a local declared without initialiser holds `0`) -/
  | lit (k : Nat)
  /-- an immutable value read into a SolidCore local -/
  | imm (name : String)
  deriving Repr, DecidableEq

/-- The model's value of an environment word in a state. -/
def EnvW.val (d : DenoteState) : EnvW → Nat
  | .sender => d.world.sender.val
  | .self => d.world.thisAddress.val
  | .lit k => k
  | .imm n => (d.immutable n).val

/-- What is in scope. `envs`: SolidCore locals holding an environment word (an argument
    temporary or callee parameter bound to `msg.sender`, say). -/
structure DScope where
  locals : List LocalLink := []
  ptrs : List PtrLink := []
  consts : List (String × EnvW) := []
  envs : List (String × EnvW) := []
  /-- SolidCore locals holding some storage pointer, not linked to a slot (a named storage
      return before its assignment, a declared alias target) -/
  refs : List String := []
  /-- SolidCore locals holding a constant `Value.fixedBytes n k` (e.g., a `bytesN` named return) -/
  fb : List (String × Nat × Nat) := []
  /-- Known value of the model's free-memory pointer (`memory 64`), when tracked -/
  fmp : Option Nat := none
  /-- Constant dynamic-array length slots currently known to satisfy `SmallArraySlot` -/
  smallArr : List Nat := []
  deriving Repr

/-- The model names a scope constrains. -/
def DScope.mnames (S : DScope) : List String :=
  S.locals.map (·.m) ++ S.consts.map (·.1) ++ S.ptrs.filterMap (·.src)

/-- The SolidCore names a scope constrains. -/
def DScope.cnames (S : DScope) : List String :=
  S.locals.map (·.c) ++ S.ptrs.map (·.c) ++ (S.envs.map (·.1) ++ (S.refs ++ S.fb.map (·.1)))

/-- `S` constrains less than `S'`. -/
structure DScope.Le (S S' : DScope) : Prop where
  locals : ∀ l ∈ S.locals, l ∈ S'.locals
  ptrs : ∀ p ∈ S.ptrs, p ∈ S'.ptrs
  consts : ∀ k ∈ S.consts, k ∈ S'.consts
  envs : ∀ e ∈ S.envs, e ∈ S'.envs
  refs : ∀ c ∈ S.refs, c ∈ S'.refs
  fb : ∀ x ∈ S.fb, x ∈ S'.fb
  fmp : ∀ fp, S.fmp = some fp → S'.fmp = some fp
  smallArr : ∀ s ∈ S.smallArr, s ∈ S'.smallArr

/-- The transaction environment a model expression may read is the entry state's. -/
structure EnvFixed (d0 d : DenoteState) : Prop where
  sender : d.world.sender.val = d0.world.sender.val
  this : d.world.thisAddress.val = d0.world.thisAddress.val
  origin : d.world.txOrigin.val = d0.world.txOrigin.val
  chain : d.world.chainId.val = d0.world.chainId.val
  value : d.world.msgValue.val = d0.world.msgValue.val
  ts : d.world.blockTimestamp.val = d0.world.blockTimestamp.val
  bn : d.world.blockNumber.val = d0.world.blockNumber.val
  base : d.world.baseFee.val = d0.world.baseFee.val
  gas : d.world.gasPrice.val = d0.world.gasPrice.val
  imm : ∀ n, (d.immutable n).val = (d0.immutable n).val

theorem EnvFixed.refl (d : DenoteState) : EnvFixed d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- An immutable the function reads: SolidCore's field has a type that keeps the word, its
    entry value is the model's (`d0.immutable n`), below `2 ^ bits`. -/
def ImmOK (X : DCtx) (d0 : DenoteState) (n : String) (bits : Nat) : Prop :=
  ∃ f, X.ctx.immutableField? n = some f ∧
    f.ty.coerceValue? (Value.word (d0.immutable n).val) = some (Value.word (d0.immutable n).val) ∧
    ImmutableMap.lookup? X.imm0 n = some (Value.word (d0.immutable n).val) ∧
    (d0.immutable n).val < 2 ^ bits

/-- The logs emitted so far agree (`LogsAgree`, from SolidCore's entry series). -/
abbrev LogsRel (X : DCtx) (d : DenoteState) (rt : Runtime) : Prop :=
  LogsAgree X.oracle X.evs X.ev0 d.world.events rt.state.events

theorem LogsRel.congr {X : DCtx} {d d' : DenoteState} {rt rt' : Runtime} (h : LogsRel X d rt)
    (hd : d'.world.events = d.world.events) (hr : rt'.state.events = rt.state.events) :
    LogsRel X d' rt' := by
  unfold LogsRel; rw [hd, hr]; exact h

/-- A local holding some storage pointer. -/
def IsRef : Option Value → Prop
  | some (.storageRef _) | some (.storageSlotRef _ _) => True
  | _ => False

/-- **The direct state relation.** -/
structure SRel (X : DCtx) (S : DScope) (d0 d : DenoteState) (rt : Runtime) : Prop where
  storage : StorageAgrees d.world rt.state
  locals : ∀ l ∈ S.locals, rt.lookupLocal? l.c = some (l.val (lookupValue d.bindings l.m)) ∧
    lookupValue d.bindings l.m < 2 ^ l.bits
  ptrs : ∀ p ∈ S.ptrs, rt.lookupLocal? p.c = some (Value.storageSlotRef (p.slotAt d) p.layout) ∧
    p.slotAt d < 2 ^ 256
  consts : ∀ k ∈ S.consts, lookupValue d.bindings k.1 = k.2.val d0
  envs : ∀ e ∈ S.envs, rt.lookupLocal? e.1 = some (Value.word (e.2.val d0))
  env : EnvFixed d0 d
  ctxEnv : X.ctx.sender = d0.world.sender.val ∧ X.ctx.self = d0.world.thisAddress.val ∧
    (X.usesTime = true → X.ctx.blockEnv.timestamp = d0.world.blockTimestamp.val)
  errors : d.errors = X.errs
  frames : rt.locals ≠ []
  refs : ∀ c ∈ S.refs, IsRef (rt.lookupLocal? c)
  fb : ∀ x ∈ S.fb, rt.lookupLocal? x.1 = some (Value.fixedBytes x.2.1 x.2.2)
  imm : rt.state.immutables = X.imm0 ∧ ∀ ib ∈ X.imms, ImmOK X d0 ib.1 ib.2
  logs : LogsRel X d rt
  fmp : ∀ fp, S.fmp = some fp → (d.world.memory 64).val = fp ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent d.world := by intro _ h; cases h
  cleanBool : X.cleanBoolSlots = true → CleanBoolSlots d.world
  smallArr : ∀ s ∈ S.smallArr, SmallArraySlot d.world s

/-- Revert agreement (`Bridge.RevertRel`): SolidCore's encoding of its datum, after the
    public-boundary `untagFixedBytes`, is the model's byte string. -/
abbrev RevertAgrees (P : Contract) (bytes : List UInt8) (rd : RevertData) : Prop :=
  VeritySolidCore.Bridge.RevertRel P bytes rd

/-- **Expression judgment.** -/
def ExprOK (X : DCtx) (S : DScope) (pre : List MStmt) (e : MExpr) (ce : CExpr) (bits : Nat)
    (nr : Bool) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt →
    (∃ d', execStmtList X.oracle X.fields d pre = .continue d' ∧ SRel X S d0 d' rt ∧
      ∃ v, evalExpr X.oracle X.fields d' e = some v ∧ v < 2 ^ bits ∧
        ExprEvals X.ctx rt ce (Value.word v) rt) ∨
    (nr = false ∧ ∃ bytes rd, execStmtList X.oracle X.fields d pre = .revertWithData bytes ∧
      ExprReverts X.ctx rt ce rd ∧ RevertAgrees X.P bytes rd)

/-- **Slot judgment**: the model computes slot `s` (never reverting); the SolidCore path `cp`
    rooted at the pointer `p` resolves from `p`'s slot to `s` with layout `lay`. -/
def SlotOK (X : DCtx) (S : DScope) (pre : List MStmt) (e : MExpr) (cp : CExpr) (p : PtrLink)
    (lay : StorageLayout) : Prop :=
  PtrPath p.c cp ∧ ∀ d0 d rt, SRel X S d0 d rt →
    ∃ d' s idxs, execStmtList X.oracle X.fields d pre = .continue d' ∧ SRel X S d0 d' rt ∧
      evalExpr X.oracle X.fields d' e = some s ∧ s < 2 ^ 256 ∧
      PathResolves X.ctx rt cp (p.slotAt d) p.layout idxs ∧
      State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout idxs = .ok (s, lay)

/-- Words fitting declared widths. -/
def WordsFit : List Nat → List Nat → Prop
  | [], [] => True
  | b :: bs, w :: ws => w < 2 ^ b ∧ WordsFit bs ws
  | _, _ => False

/-- Model words `mws` and SolidCore words `cws` matching entry return specs `(bits, shift)`:
    each SolidCore word fits in `bits` and the model word is left-shifted by `shift` bits
    (`shift = 0` for word types, `shift = 8 * (32 - n)` for `bytesN`). -/
def WordsMatch : List (Nat × Nat) → List Nat → List Nat → Prop
  | [], [], [] => True
  | (b, sh) :: rs, w :: mws, v :: cws => v < 2 ^ b ∧ w = v * 2 ^ sh ∧ WordsMatch rs mws cws
  | _, _, _ => False

/-! ## Declared names and the shape of SolidCore's local frames -/

/-- The names a SolidCore statement declares in the current (head) frame. Statements under a
    `block` declare in the block's own frame, which is popped. -/
def declsOf : CStmt → List String
  | .varDecl _ x _ => [x]
  | .storageAlias x _ => [x]
  | .storageAliasFrom x _ => [x]
  | .storageAliasFromPath x _ _ => [x]
  | .ifElse _ t e => declsOf t ++ declsOf e
  | _ => []

def declsOfList (ss : List CStmt) : List String := ss.flatMap declsOf

/-- Binding `c` in frame `i` of a local environment. -/
def frameLookup (L : LocalEnv) (i : Nat) (c : String) : Option Value :=
  L[i]?.bind (Frame.lookup? · c)

/-- **Frame shape.** Same number of frames, and no frame gains a name, except the head frame,
    which may gain the names in `D`. Assignments keep the shape; declarations extend the head
    frame. -/
def Shape (D : List String) (L L' : LocalEnv) : Prop :=
  L'.length = L.length ∧
    ∀ i c, (i = 0 → c ∉ D) → frameLookup L i c = none → frameLookup L' i c = none

/-- How a statement slice may end besides falling through: as the entry function (`entry
    rets`: the model stops with the returned words), or as an internal callee whose
    SolidCore `return` the model's inlined slice continues past (`callee cr`: the returned
    words are the values of the model expressions `cr`, of the given widths). -/
inductive Mode where
  | entry (rets : List (Nat × Nat))
  | callee (cr : List (MExpr × Nat))
  /-- an internal callee returning a storage pointer through its named return `r` (the
      SolidCore local, declared with the callee's frame): at `return;` the pointer is the slot
      held by the model binding `m`, with layout `lay` -/
  | calleePtr (r m : String) (lay : StorageLayout)

/-- In pointer-return mode the named return is not among the names `D` (so popping a frame
    that may declare `D` keeps its binding). -/
def Mode.retFree : Mode → List String → Prop
  | .calleePtr r _ _, D => r ∉ D
  | _, _ => True

/-- A callee's return: the words, and what the caller needs back (storage, environment,
    error table). -/
def CalleeRet (X : DCtx) (smallArr : List Nat) (d0 : DenoteState) (cr : List (MExpr × Nat))
    (d' : DenoteState) (rt' : Runtime) (vs : List Value) : Prop :=
  (∃ ws, evalExprList X.oracle X.fields d' (cr.map (·.1)) = some ws ∧ vs = ws.map Value.word ∧
    WordsFit (cr.map (·.2)) ws) ∧
  StorageAgrees d'.world rt'.state ∧ EnvFixed d0 d' ∧ d'.errors = X.errs ∧
    rt'.state.immutables = X.imm0 ∧ LogsRel X d' rt' ∧
    (X.cleanBoolSlots = true → CleanBoolSlots d'.world) ∧
    (∀ s ∈ smallArr, SmallArraySlot d'.world s)

/-- **Outcome relation** of a statement slice. `S'` is the scope after a fall-through, `D`
    the names the SolidCore side may declare in the head frame, `ft` "may fall through",
    `rv` "may return to the caller" (callee mode). -/
def OutRel (X : DCtx) (S' : DScope) (d0 : DenoteState) (D : List String) (ft rv : Bool)
    (md : Mode) (rt : Runtime) : StmtOutcome → Result → Prop
  | .continue d', .normal rt' => ft = true ∧ SRel X S' d0 d' rt' ∧ Shape D rt.locals rt'.locals
  | .stop d', .returned rt' vs => match md with
      | .entry rets => d'.observedStop = false ∧ ∃ mws cws,
          d'.observedReturnWords = some mws ∧ vs = cws.map Value.word ∧ WordsMatch rets mws cws ∧
          StorageAgrees d'.world rt'.state ∧ LogsRel X d' rt'
      | _ => False
  | .continue d', .returned rt' vs => match md with
      | .entry _ => False
      | .callee cr => rv = true ∧ CalleeRet X S'.smallArr d0 cr d' rt' vs
      | .calleePtr r m lay => rv = true ∧ vs = [] ∧ CalleeRet X S'.smallArr d0 [] d' rt' [] ∧
          rt'.lookupLocal? r = some (Value.storageSlotRef (lookupValue d'.bindings m) lay) ∧
          lookupValue d'.bindings m < 2 ^ 256 ∧ Shape D rt.locals rt'.locals
  | .revertWithData bytes, .reverted _ rd => RevertAgrees X.P bytes rd
  | _, _ => False

/-- **Statement judgment** (one SolidCore statement), from scope `S` to scope `S'`. -/
def StmtOK (X : DCtx) (S S' : DScope) (ft rv : Bool) (md : Mode) (ms : List MStmt)
    (cs : CStmt) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt → ∃ r, StmtEvals X.table X.ctx rt cs r ∧
    OutRel X S' d0 (declsOf cs) ft rv md rt (execStmtList X.oracle X.fields d ms) r

/-- **Statement-list judgment** (a SolidCore statement list). -/
def StmtListOK (X : DCtx) (S S' : DScope) (ft rv : Bool) (md : Mode) (ms : List MStmt)
    (css : List CStmt) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt → ∃ r, StmtListEvals X.table X.ctx rt css r ∧
    OutRel X S' d0 (declsOfList css) ft rv md rt (execStmtList X.oracle X.fields d ms) r

end VeritySolidCore.Direct
