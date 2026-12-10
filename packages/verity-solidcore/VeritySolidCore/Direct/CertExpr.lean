import VeritySolidCore.Direct.Views
import VeritySolidCore.Direct.ScopeOps
import VeritySolidCore.Direct.ArithRules3
import VeritySolidCore.Checker
import VeritySolidCore.Direct.Layout
import VeritySolidCore.Direct.Assigned
import VeritySolidCore.Direct.EventRules
import VeritySolidCore.Direct.ArithViews
import VeritySolidCore.Direct.EnumRules
import VeritySolidCore.Direct.FixedBytesRules
import VeritySolidCore.Direct.FB32Rules
import VeritySolidCore.Direct.Round8Rules
import VeritySolidCore.Direct.ArrayRules

/-!
# Direct certificates: slots and expressions

A certificate is a tree of rule names with the few data the programs do not determine
(prelude split points, widths). The checker `chkExpr` reads both programs through the views
and returns the width and the never-reverts flag; `chkExpr_sound` proves `ExprOK`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- What the checker knows statically about a function's context. -/
structure DStatic where
  fields : List Field
  errs : List ErrorDef
  P : Contract
  table : FunctionTable
  /-- the model's event declarations -/
  evs : List EventDef := []
  /-- SolidCore's arithmetic mode here: checked, or inside `unchecked` -/
  checked : Bool := true
  /-- an optional small table the checker looks callees up in, instead of `table` (every
      entry agrees with `table`'s lookup: `DStatic.SubOK`) -/
  sub : Option FunctionTable := none

/-- The callee the checker uses for a name: from the small table if there is one. -/
def DStatic.lk (st : DStatic) (g : String) : Option InternalFunction :=
  match st.sub with
  | none => st.table.lookup? g
  | some t => t.lookup? g

/-- Every lookup that succeeds in `t` gives the same function in `T`. -/
def SubTable (t T : FunctionTable) : Prop :=
  ∀ g G, t.lookup? g = some G → T.lookup? g = some G

/-- The small table, if any, agrees with the function table. -/
def DStatic.SubOK (st : DStatic) : Prop := ∀ t, st.sub = some t → SubTable t st.table

theorem DStatic.SubOK.of_none {st : DStatic} (h : st.sub = none) : st.SubOK := by
  intro t ht; rw [h] at ht; cases ht

theorem DStatic.SubOK.lk {st : DStatic} (h : st.SubOK) {g : String} {G : InternalFunction}
    (hg : st.lk g = some G) : st.table.lookup? g = some G := by
  unfold DStatic.lk at hg
  cases hs : st.sub with
  | none => rw [hs] at hg; exact hg
  | some t => rw [hs] at hg; exact h t hs g G hg

/-- The assumptions a certificate declares it relies on. -/
structure DAssume where
  mappings : Bool := false
  errors : List (String × List Nat) := []
  /-- the certificate relates a SolidCore `revert`, which reads the context's error table -/
  reverts : Bool := false
  /-- the events emitted, with their argument widths -/
  events : List (String × List Nat) := []
  /-- the immutables read, with their widths -/
  imms : List (String × Nat) := []
  /-- whether the certificate reads `block.timestamp` -/
  usesTime : Bool := false
  /-- whether the certificate hashes word-only `abi.encode(…)` via memory -/
  wordEncodeKeccak : Bool := false
  /-- whether the certificate relies on clean `< 256` bool storage slots -/
  cleanBoolSlots : Bool := false
  /-- whether the certificate hashes 32-byte dynamic-array base slots -/
  arrayKeccak : Bool := false
  /-- constant dynamic-array length slots assumed to satisfy `SmallArraySlot` at entry -/
  smallArraySlots : List Nat := []
  deriving Repr

/-- A dynamic context conforms to the static data and the declared assumptions. -/
structure Conforms (X : DCtx) (st : DStatic) (A : DAssume) : Prop where
  fields : X.fields = st.fields
  errs : X.errs = st.errs
  P : X.P = st.P
  table : X.table = st.table
  evs : X.evs = st.evs
  layout : X.ctx.storageFields = st.P.storageFields
  checked : X.ctx.checked = st.checked
  keccak : A.mappings = true → MappingKeccakAgrees X.oracle
  errors : ∀ e ∈ A.errors, ErrorAgrees X e.1 e.2
  reverts : A.reverts = true → X.ctx.errorDecls = st.P.errorDecls
  events : ∀ e ∈ A.events, EventOK X e.1 e.2
  imms : ∀ ib ∈ A.imms, ib ∈ X.imms
  sub : st.SubOK
  usesTime : A.usesTime = true → X.usesTime = true := by intro h; cases h
  wordEncodeKeccak : A.wordEncodeKeccak = true → WordEncodeKeccakAgrees X.oracle := by intro h; cases h
  cleanBool : X.cleanBoolSlots = A.cleanBoolSlots := by rfl
  arrayKeccak : A.arrayKeccak = true → ArrayKeccakAgrees X.oracle := by intro h; cases h

theorem Conforms.lk {X : DCtx} {st : DStatic} {A : DAssume} (hX : Conforms X st A)
    {g : String} {G : InternalFunction} (hg : st.lk g = some G) : X.table.lookup? g = some G :=
  hX.table ▸ hX.sub.lk hg

theorem Conforms.chkT {X : DCtx} {st : DStatic} {A : DAssume} (hX : Conforms X st A)
    (h : st.checked = true) : X.ctx.checked = true := hX.checked.trans h

def ensure (b : Bool) : Option Unit := if b then some () else none

theorem ensure_eq {b : Bool} {u : Unit} (h : ensure b = some u) : b = true := by
  unfold ensure at h; split at h <;> simp_all

/-! ## Comparisons -/

/-- The comparisons beyond `<` and `>`. -/
inductive CmpK where
  | eq | ne | ge | le
  deriving Repr

def CmpK.mk : CmpK → MExpr → MExpr → MExpr
  | .eq => .eq | .ne => mNe | .ge => .ge | .le => .le

def CmpK.isOp : CmpK → BinaryOp → Bool
  | .eq, .eq | .ne, .ne | .ge, .ge | .le, .le => true
  | _, _ => false

def CmpK.op : CmpK → BinaryOp
  | .eq => .eq | .ne => .ne | .ge => .ge | .le => .le

/-- The model's comparison, read backwards. -/
def cmpM? : CmpK → MExpr → Option (MExpr × MExpr)
  | .eq, .eq a b => some (a, b)
  | .ne, .logicalNot (.eq a b) => some (a, b)
  | .ge, .ge a b => some (a, b)
  | .le, .le a b => some (a, b)
  | _, _ => none

theorem cmpM?_eq {k : CmpK} {e a b : MExpr} (h : cmpM? k e = some (a, b)) : e = k.mk a b := by
  unfold cmpM? at h; split at h <;> cases h <;> rfl

theorem CmpK.isOp_eq {k : CmpK} {op : BinaryOp} (h : k.isOp op = true) : op = k.op := by
  cases k <;> cases op <;> simp_all [CmpK.isOp, CmpK.op]

theorem CmpK.spec {X : DCtx} (k : CmpK) {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    ∃ f, BinSpec X k.mk k.op bl br 1 f := by
  cases k
  · exact ⟨_, binSpec_eq hl hr⟩
  · exact ⟨_, binSpec_ne hl hr⟩
  · exact ⟨_, binSpec_ge hl hr⟩
  · exact ⟨_, binSpec_le hl hr⟩

def isSub : BinaryOp → Bool | .sub => true | _ => false
theorem isSub_eq {op : BinaryOp} (h : isSub op = true) : op = .sub := by
  unfold isSub at h; split at h <;> simp_all

/-- The model's bitwise operator, read backwards. -/
def bitM? : BitK → MExpr → Option (MExpr × MExpr)
  | .band, .bitAnd a b => some (a, b)
  | .bor, .bitOr a b => some (a, b)
  | .bxor, .bitXor a b => some (a, b)
  | _, _ => none

theorem bitM?_eq {k : BitK} {e a b : MExpr} (h : bitM? k e = some (a, b)) : e = k.mk a b := by
  unfold bitM? at h; split at h <;> cases h <;> rfl

/-- The model's checked-sub tail read backwards: the operands. -/
def unCheckedSubTail (t : String) (tail : List MStmt) : Option (MExpr × MExpr) :=
  match tail with
  | [s1, s2] => do
      let (t1, z) ← MSV.letVar? s1
      let (c, th, el) ← MSV.ite? s2
      match th, el with
      | [p], [asg] => do
          let (t2, dif) ← MSV.assignVar? asg
          let (a, b) ← MV.sub? dif
          let (a2, b2) ← MV.lt? c
          ensure (t1 == t && t2 == t && MV.lit? z == some 0 && MSV.isPanicOverflow p &&
            MV.mexprEq a2 a && MV.mexprEq b2 b)
          some (a, b)
      | _, _ => none
  | _ => none

/-! ## Certificates -/

/-- An administrative step around a mapping key: the model's `let` of a temporary, the
    model's cleanup mask, SolidCore's `uintCleanup`. -/
inductive KOp where
  | letT
  | mask
  | cleanup
  | castFit
  deriving Repr, DecidableEq

/-- Key certificates: a linked local or an environment word, possibly let-bound by the
    model first, possibly under administrative steps. -/
inductive KCert where
  /-- `ops` (outermost first) around the key `k` -/
  | chain (k : KCert) (ops : List KOp)
  | loc (i : Nat)
  | env (i : Nat)
  | letLoc (i : Nat)
  | letEnv (i : Nat)
  /-- an environment word read directly on both sides -/
  | envD (w : EnvW)
  | letEnvD (w : EnvW)
  /-- a model binding the scope knows holds an environment word (`S.consts[i]`) -/
  | constD (i : Nat)
  deriving Repr

/-- The model statements of a key's prelude. -/
def KCert.preLen : KCert → Nat
  | .chain k ops => k.preLen + ops.count .letT
  | .loc _ | .env _ | .envD _ | .constD _ => 0
  | .letLoc _ | .letEnv _ | .letEnvD _ => 1



/-- Slot certificates. -/
inductive SCert where
  /-- the model constant `x` against the pointer `S.ptrs[pi]` -/
  | root (pi : Nat)
  /-- a struct member at word offset 0 -/
  | member0 (s : SCert)
  /-- a struct member at a positive word offset -/
  | member (s : SCert)
  /-- a mapping entry with key `k`; `nb` = base prelude length -/
  | mapping (nb : Nat) (s : SCert) (k : KCert)
  /-- a `bytes32`-keyed mapping entry using `S.locals[i]` (`fb32 = true`), with 0 or 1 `letVar` -/
  | mappingFB32 (nb : Nat) (s : SCert) (i : Nat) (letStep : Bool)
  /-- a let-bound slot temporary (`pre ++ [letVar t e']`, `localVar t`) -/
  | letT (s : SCert)
  /-- a fixed-size storage array element at constant index `k < size` (`nb` = base prelude length) -/
  | fixedArrayConst (nb : Nat) (s : SCert)
  deriving Repr

/-- Whether a slot certificate terminates in a mapping keccak lookup (hence disjoint from `smallArr`). -/
def SCert.isMap : SCert → Bool
  | .mapping .. | .mappingFB32 .. => true
  | .letT s => s.isMap
  | _ => false

/-- Expression certificates. -/
inductive ECert where
  | lit (bits : Nat)
  | local (i : Nat)
  | cleanup (c : ECert)
  | mask (k : Nat) (c : ECert)
  | letT (c : ECert)
  /-- a temporary rebound by `assignVar` (a merged branch's result) -/
  | asgT (c : ECert)
  | lt (nl : Nat) (cl cr : ECert)
  | gt (nl : Nat) (cl cr : ECert)
  | checkedAdd (nl : Nat) (cl cr : ECert)
  | storageField
  | packed (raw : String) (o bytes : Nat) (s : SCert)
  | widen (bits : Nat) (c : ECert)
  /-- the model's `!!x` of a bit -/
  | notnot (c : ECert)
  /-- SolidCore's `!ce` against `Expr.logicalNot e` or `Expr.eq e (Expr.literal 0)` -/
  | lnot (c : ECert)
  /-- SolidCore's `ce != 0` against a 1-bit model expression `e` -/
  | neZeroBool (c cz : ECert)
  /-- the model's `!(e == 0)` on a 1-bit expression `ce` -/
  | notEq0Bool (c : ECert)
  /-- a packed `bool` member, read by the model as `!!(lane)` -/
  | packedBool (raw : String) (o : Nat) (s : SCert)
  /-- `==`, `!=`, `>=`, `<=` -/
  | cmp (k : CmpK) (nl : Nat) (cl cr : ECert)
  /-- checked `-` -/
  | checkedSub (nl : Nat) (cl cr : ECert)
  /-- a whole-word member (`scalar` layout), read raw (`uint256`) or masked (`address`) -/
  | scalarRead (raw : String) (bytes : Nat) (s : SCert)
  /-- an environment word read on both sides (`msg.sender`, `address(this)`) -/
  | env (w : EnvW)
  /-- an environment word read by the model, against the SolidCore local `S.envs[i]` -/
  | envLocal (i : Nat)
  /-- `&`, `|`, `^` -/
  | bit (k : BitK) (nl : Nat) (cl cr : ECert)
  /-- `uintN(x)` of a value already below `2 ^ n` -/
  | castFit (c : ECert)
  /-- `uintN(x)` narrowing, the model's mask -/
  | castMask (c : ECert)
  /-- `k ? a : b` with a constant condition -/
  | ternaryConst (c : ECert)
  /-- an immutable -/
  | immutable
  /-- an operator pure on both sides: wrapping `+ - * **` (unchecked only), `<< >>` -/
  | arith (k : ArK) (nl : Nat) (cl cr : ECert)
  /-- SolidCore's unchecked `uintCleanup n` (truncation) against the model's mask -/
  | cleanupWrap (c : ECert)
  /-- a checked operation with a model tail: `*`, `/`, `%`, narrow `+`, `**` -/
  | tail (k : TK) (nl : Nat) (cl cr : ECert)
  /-- `E(x)` (enum conversion) of a value its width bounds by the largest member -/
  | enumFit (c : ECert)
  /-- `e & mask` against a constant word `w` with `w &&& mask = w` (e.g. `bytesN` high-bit mask) -/
  | maskWord (c : ECert)
  /-- `~x` (256-bit bitwise complement) -/
  | bitNot (c : ECert)
  /-- `c ? a : b` against `pc ++ [let t := 0, ite ec (pa ++ [t := ea]) (pb ++ [t := eb])]` -/
  | ternary (cc ca cb : ECert)
  /-- `block.timestamp` -/
  | blockTimestamp
  /-- short-circuit `&&` (`isOr = false`) or `||` (`isOr = true`) -/
  | shortCircuit (isOr : Bool) (ca cb : ECert)
  /-- redundant enum range guard `ite (lt e k) [] [panicCode 33]` with `2 ^ b ≤ k < 2 ^ 256` -/
  | guardLt (c : ECert)
  /-- hoisted immutable local `(c, EnvW.imm n) ∈ S.envs` against `Expr.immutable n` -/
  | immLocal (i : Nat)
  /-- `arr.length` on a dynamic storage array -/
  | arrayLen (sc : SCert)
  /-- trailing dead `letVar t (literal 0)` after `pre` (not read by `e`) -/
  | dlet (c : ECert)
  deriving Repr

/-- The environment word a model expression reads. -/
def envOf? : MExpr → Option EnvW
  | .caller => some .sender
  | .contractAddress => some .self
  | _ => none

/-- The environment word a SolidCore expression reads. -/
def cenvOf? : CExpr → Option EnvW
  | .caller => some .sender
  | .self => some .self
  | _ => none

theorem envOf?_eq {e : MExpr} {w : EnvW} (h : envOf? e = some w) : e = w.mexpr := by
  unfold envOf? at h; split at h <;> cases h <;> rfl

theorem envOf?_ok {e : MExpr} {w : EnvW} (h : envOf? e = some w) : w.ok = true := by
  unfold envOf? at h; split at h <;> cases h <;> rfl

theorem envOf?_nonImm {e : MExpr} {w : EnvW} (h : envOf? e = some w) : w.isImm = false := by
  unfold envOf? at h; split at h <;> cases h <;> rfl

theorem cenvOf?_eq {e : CExpr} {w : EnvW} (h : cenvOf? e = some w) : e = w.cexpr := by
  unfold cenvOf? at h; split at h <;> cases h <;> rfl

theorem cenvOf?_nonImm {e : CExpr} {w : EnvW} (h : cenvOf? e = some w) : w.isImm = false := by
  unfold cenvOf? at h; split at h <;> cases h <;> rfl

/-- The model expression reads the environment word (a literal for a constant). -/
def envMatch (e : MExpr) : EnvW → Bool
  | .lit k => MV.lit? e == some k
  | .imm n => MV.immutable? e == some n
  | w => envOf? e == some w

theorem envMatch_eq {e : MExpr} {w : EnvW} (h : envMatch e w = true) : e = w.mexpr := by
  cases w with
  | lit k => simp only [envMatch, beq_iff_eq] at h; exact MV.lit?_eq h
  | sender => simp only [envMatch, beq_iff_eq] at h; exact envOf?_eq h
  | self => simp only [envMatch, beq_iff_eq] at h; exact envOf?_eq h
  | imm n => simp only [envMatch, beq_iff_eq] at h; exact MV.immutable?_eq h

/-! ## Mapping keys -/

/-- Check a key atom (no prelude). -/
def chkKeyAtom (S : DScope) (env : Bool) (i : Nat) (ek : MExpr) (ck : CExpr) : Option Nat :=
  if env then do
    let (c, w) ← S.envs[i]?
    ensure (envMatch ek w && CV.var? ck == some c && w.ok)
    some w.bits
  else do
    let l ← S.locals[i]?
    ensure (!l.fb32 && MV.read? ek == some l.m && CV.var? ck == some l.c)
    some l.bits

/-- A direct environment-word key. -/
def chkKeyEnv (w : EnvW) (ek : MExpr) (ck : CExpr) : Option Nat := do
  ensure (envOf? ek == some w && cenvOf? ck == some w)
  some w.bits

/-- A mask literal `2 ^ n - 1`: its `n`. -/
def maskBits? (k : Nat) : Option Nat :=
  if k + 1 = 2 ^ Nat.log2 (k + 1) && Nat.log2 (k + 1) ≤ 256 then some (Nat.log2 (k + 1)) else none

theorem maskBits?_eq {k n : Nat} (h : maskBits? k = some n) : k = 2 ^ n - 1 ∧ n ≤ 256 := by
  unfold maskBits? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h; omega
  · cases h

/-- Peel the administrative steps `ops` (outermost first) of a key. -/
def chkKeyOps (S : DScope) (base : List MStmt → MExpr → CExpr → Option Nat) :
    List KOp → List MStmt → MExpr → CExpr → Option Nat
  | [], kpre, ek, ck => base kpre ek ck
  | .letT :: ops, kpre, ek, ck => do
      let last ← kpre.getLast?
      let (t, e0) ← MSV.letVar? last
      let t' ← MV.lvar? ek
      ensure (t == t' && !(S.mnames.contains t))
      chkKeyOps S base ops kpre.dropLast e0 ck
  | .mask :: ops, kpre, ek, ck => do
      let (e0, m) ← MV.bitAnd? ek
      let k ← MV.lit? m
      let n ← maskBits? k
      let b ← chkKeyOps S base ops kpre e0 ck
      ensure (decide (b ≤ n))
      some b
  | .cleanup :: ops, kpre, ek, ck => do
      let (n, ck0) ← CV.cleanup? ck
      let b ← chkKeyOps S base ops kpre ek ck0
      ensure (decide (0 < n) && decide (n ≤ 256) && decide (b ≤ n))
      some b
  | .castFit :: ops, kpre, ek, ck => do
      let (n, ck0) ← CV.uintCast? ck
      let b ← chkKeyOps S base ops kpre ek ck0
      ensure (decide (0 < n) && decide (n ≤ 256) && decide (b ≤ n))
      some b

/-- Check a mapping key; returns its width. -/
def chkKey (S : DScope) : KCert → List MStmt → MExpr → CExpr → Option Nat
  | .chain k ops, kpre, ek, ck => chkKeyOps S (chkKey S k) ops kpre ek ck
  | .loc i, kpre, ek, ck => do ensure kpre.isEmpty; chkKeyAtom S false i ek ck
  | .env i, kpre, ek, ck => do ensure kpre.isEmpty; chkKeyAtom S true i ek ck
  | .envD w, kpre, ek, ck => do ensure kpre.isEmpty; chkKeyEnv w ek ck
  | .constD i, kpre, ek, ck => do
      let (m, w) ← S.consts[i]?
      ensure (kpre.isEmpty && MV.lvar? ek == some m && cenvOf? ck == some w && w.ok)
      some w.bits
  | .letLoc i, kpre, ek, ck => keyLet S (chkKeyAtom S false i) kpre ek ck
  | .letEnv i, kpre, ek, ck => keyLet S (chkKeyAtom S true i) kpre ek ck
  | .letEnvD w, kpre, ek, ck => keyLet S (chkKeyEnv w) kpre ek ck
where
  keyLet (S : DScope) (atom : MExpr → CExpr → Option Nat) (kpre : List MStmt) (ek : MExpr)
      (ck : CExpr) : Option Nat :=
    match kpre with
    | [s] => do
        let (t, e0) ← MSV.letVar? s
        let t' ← MV.lvar? ek
        ensure (t == t' && !(S.mnames.contains t))
        atom e0 ck
    | _ => none

/-! ## Slot checker -/

/-- A struct member: its word offset and layout (the kernel-reducible cursor `memberSlotN?`,
    proved equal to SolidCore's well-founded one; nested structs allowed). -/
def memberAt (lay : StorageLayout) (ord : Nat) : Option (Nat × StorageLayout) :=
  match lay with
  | .struct ls => memberSlotN? ord { slot := 0, offset := 0 } ls
  | _ => none

/-- A mapping layout: key type and value layout. -/
def mappingOf (lay : StorageLayout) : Option (Ty × StorageLayout) :=
  match lay with
  | .mapping kty v => some (kty, v)
  | _ => none

/-- Key types SolidCore's mapping step accepts for a key of the given width. -/
def keyTyOK : Ty → Nat → Bool
  | .uint256, b => decide (b ≤ 256)
  | .address, b => decide (b ≤ 256)
  | .bool, b => decide (b ≤ 1)
  | _, _ => false

/-- The model's three-statement mapping-slot prelude, read backwards: key and base. -/
def unMappingTail (t : String) (tail : List MStmt) : Option (MExpr × MExpr) :=
  match tail with
  | [s1, s2, s3] => do
      let (a1, ek) ← MSV.mstore? s1
      let (a2, eb) ← MSV.mstore? s2
      let (t', k) ← MSV.letVar? s3
      let (o, z) ← MV.keccak? k
      ensure (MV.lit? a1 == some 0 && MV.lit? a2 == some 32 && t' == t &&
        MV.lit? o == some 0 && MV.lit? z == some 64)
      some (ek, eb)
  | _ => none

/-- The model binding `x` holds the pointer's root slot. -/
def rootOK (S : DScope) (p : PtrLink) (x : String) : Bool :=
  match p.src with
  | none => S.consts.contains (x, EnvW.lit p.slot)
  | some m => m == x && p.slot == 0

/-- A model constant `x = b` whose value plus `k` is the constant pointer's slot. -/
def constOffOK (S : DScope) (p : PtrLink) (x : String) (k : Nat) : Bool :=
  S.consts.any fun c => c.1 == x && match c.2 with
    | .lit b => decide ((b + k) % 2 ^ 256 = p.slot)
    | _ => false

/-- The model expression `e` denotes the pointer's slot: a binding holding it, or a binding
    plus a word offset (a pointer to a struct member of a linked struct). -/
def rootExprOK (S : DScope) (p : PtrLink) : MExpr → Bool
  | .localVar x => rootOK S p x
  | .add (.localVar x) (.literal k) => decide (k < 2 ^ 256) && match p.src with
      | none => constOffOK S p x k
      | some m => m == x && p.slot == k && k != 0
  | _ => false

/-- Check a slot computation; returns the pointer and the layout at the slot. -/
def chkSlot (st : DStatic) (A : DAssume) (S : DScope) :
    SCert → List MStmt → MExpr → CExpr → Option (PtrLink × StorageLayout)
  | .root pi, pre, e, ce => do
      let p ← S.ptrs[pi]?
      let c ← CV.var? ce
      ensure (pre.isEmpty && c == p.c && rootExprOK S p e)
      some (p, p.layout)
  | .member0 s, pre, e, ce => do
      let (b, i) ← CV.index? ce
      let ord ← CV.word? i
      let (p, lay) ← chkSlot st A S s pre e b
      let (off, lay') ← memberAt lay ord
      ensure (off == 0 && decide (ord < 2 ^ 256))
      some (p, lay')
  | .member s, pre, e, ce => do
      let (b, i) ← CV.index? ce
      let ord ← CV.word? i
      let (e', l) ← MV.add? e
      let n ← MV.lit? l
      let (p, lay) ← chkSlot st A S s pre e' b
      let (off, lay') ← memberAt lay ord
      ensure (off == n && decide (ord < 2 ^ 256) && decide (n < 2 ^ 256))
      some (p, lay')
  | .mapping nb s k, pre, e, ce => do
      let (b, ck) ← CV.index? ce
      let t ← MV.lvar? e
      let kpre := (pre.drop nb).take k.preLen
      let (ek, eb) ← unMappingTail t (pre.drop (nb + k.preLen))
      let bits ← chkKey S k kpre ek ck
      let (p, lay) ← chkSlot st A S s (pre.take nb) eb b
      let (kty, lay') ← mappingOf lay
      ensure (A.mappings && pre.length == nb + k.preLen + 3 && keyTyOK kty bits &&
        decide (bits ≤ 256) && exprOnlyEnvAndUnwrittenLocals [] eb &&
        exprOnlyEnvAndUnwrittenLocals (asgL kpre) eb && !(S.mnames.contains t))
      some (p, lay')
  | .mappingFB32 nb s i letStep, pre, e, ce => do
      let (b, ck) ← CV.index? ce
      let t ← MV.lvar? e
      let l ← S.locals[i]?
      let kl := if letStep then 1 else 0
      let kpre := (pre.drop nb).take kl
      let (ek, eb) ← unMappingTail t (pre.drop (nb + kl))
      let (p, lay) ← chkSlot st A S s (pre.take nb) eb b
      let (kty, lay') ← mappingOf lay
      let keyOk : Bool := if letStep then
          match kpre with
          | [s0] => match MSV.letVar? s0 with
              | some (t', e0) => MV.lvar? ek == some t' && MV.read? e0 == some l.m &&
                  !(S.mnames.contains t')
              | none => false
          | _ => false
        else MV.read? ek == some l.m
      ensure (A.mappings && pre.length == nb + kl + 3 && l.fb32 && decide (l.bits ≤ 256) &&
        CV.var? ck == some l.c && (match kty with | .fixedBytes 32 => true | _ => false) &&
        keyOk && exprOnlyEnvAndUnwrittenLocals [] eb &&
        exprOnlyEnvAndUnwrittenLocals (asgL kpre) eb && !(S.mnames.contains t))
      some (p, lay')
  | .letT s, pre, e, ce => do
      let t ← MV.lvar? e
      let last ← pre.getLast?
      let (t', e') ← MSV.letVar? last
      ensure (t == t' && !(S.mnames.contains t))
      chkSlot st A S s pre.dropLast e' ce
  | .fixedArrayConst nb s, pre, e, ce => do
      let (b, ck) ← CV.index? ce
      let k ← CV.word? ck
      let ts ← MV.lvar? e
      match pre.drop nb with
      | [s0, s1, s2] =>
          let (ti, ek) ← MSV.letVar? s0
          let (cond, mt, me) ← MSV.ite? s1
          let (el, esz) ← MV.lt? cond
          let size ← MV.lit? esz
          let (ts', eadd) ← MSV.letVar? s2
          let (eb, eti) ← MV.add? eadd
          let (p, lay) ← chkSlot st A S s (pre.take nb) eb b
          let (sz', elay) ← (match lay with | .fixedArray n el => some (n, el) | _ => none)
          let (off, lay') ← StorageLayout.arrayElementOffsetAndLayout? k elay
          let isP50 := match me with | [.panicCode (.literal 50)] => true | _ => false
          ensure (pre.length == nb + 3 && MV.lit? ek == some k && MV.lvar? el == some ti &&
            mt.isEmpty && isP50 && ts' == ts && MV.lvar? eti == some ti && sz' == size &&
            off == k && decide (k < size) && decide (size < 2 ^ 256) &&
            exprOnlyEnvAndUnwrittenLocals [ti] eb && !(S.mnames.contains ti) &&
            !(S.mnames.contains ts))
          some (p, lay')
      | _ => none

/-! ## Slot checker soundness -/

section
variable {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}

theorem contains_mem {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : l.contains a = true) :
    a ∈ l := List.contains_iff_mem.mp h

theorem not_mem_of_contains {l : List String} {a : String} (h : (!l.contains a) = true) :
    a ∉ l := by simpa using h

@[simp] theorem obind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp [bind, Option.bind]

theorem rootOK_sound {X : DCtx} {p : PtrLink} {x : String} (h : rootOK S p x = true) :
    ∀ d0 d rt, SRel X S d0 d rt → lookupValue d.bindings x = p.slotAt d := by
  unfold rootOK at h
  cases hs : p.src with
  | none => rw [hs] at h; exact rootConst_eval (contains_mem h) hs
  | some m =>
      rw [hs] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hz⟩ := h
      exact rootSrc_eval hs hz

theorem constOffOK_sound {X : DCtx} {p : PtrLink} {x : String} {k : Nat}
    (h : constOffOK S p x k = true) (hsrc : p.src = none) (hk : k < 2 ^ 256) :
    ∀ d0 d rt, SRel X S d0 d rt →
      evalExpr X.oracle X.fields d (.add (.localVar x) (.literal k)) = some (p.slotAt d) := by
  obtain ⟨⟨x', w⟩, hc, hm⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨rfl, hw⟩ := hm
  cases w with
  | lit b => exact rootConstOff_eval hc hsrc hk (by simpa using hw)
  | _ => simp at hw

theorem rootExprOK_sound {X : DCtx} {p : PtrLink} {e : MExpr} (h : rootExprOK S p e = true) :
    ∀ d0 d rt, SRel X S d0 d rt → evalExpr X.oracle X.fields d e = some (p.slotAt d) := by
  unfold rootExprOK at h
  split at h
  · intro d0 d rt hR; rw [eval_localVar, rootOK_sound h d0 d rt hR]
  · rename_i x k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    cases hs : p.src with
    | none => rw [hs] at h; exact constOffOK_sound h hs hk
    | some m =>
        rw [hs] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
        obtain ⟨⟨rfl, hz⟩, hk0⟩ := h
        exact rootOff_eval hs hz hk0 hk
  · cases h

theorem chkSlot_root_sound {pi : Nat} {pre : List MStmt} {e : MExpr} {ce : CExpr}
    {p : PtrLink} {lay : StorageLayout} (h : chkSlot st A S (.root pi) pre e ce = some (p, lay)) :
    p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay := by
  simp only [chkSlot, obind_eq_some] at h
  obtain ⟨p', hp, c, hc, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨⟨rfl, rfl⟩, hk⟩ := he'
  rw [CV.var?_eq hc]
  exact ⟨List.mem_of_getElem? hp, slotOK_rootE (List.mem_of_getElem? hp) (rootExprOK_sound hk)⟩

theorem memberAt_eq {lay : StorageLayout} {ord : Nat} {r : Nat × StorageLayout}
    (h : memberAt lay ord = some r) :
    ∃ ls, lay = .struct ls ∧ StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some r := by
  unfold memberAt at h; split at h
  · exact ⟨_, rfl, memberSlotN?_sound h⟩
  · cases h

theorem mappingOf_eq {lay : StorageLayout} {r : Ty × StorageLayout} (h : mappingOf lay = some r) :
    lay = .mapping r.1 r.2 := by
  unfold mappingOf at h; split at h
  · cases h; rfl
  · cases h

theorem keyTyOK_cases {kty : Ty} {b : Nat} (h : keyTyOK kty b = true) :
    kty = Ty.uint256 ∨ kty = Ty.address ∨ (kty = Ty.bool ∧ b ≤ 1) := by
  unfold keyTyOK at h; split at h <;> simp_all

theorem unMappingTail_eq {t : String} {tail : List MStmt} {ek eb : MExpr}
    (h : unMappingTail t tail = some (ek, eb)) : tail = mappingSlotTail t ek eb := by
  unfold unMappingTail at h
  split at h
  · rename_i s1 s2 s3
    simp only [obind_eq_some] at h
    obtain ⟨⟨a1, ek'⟩, h1, ⟨a2, eb'⟩, h2, ⟨t', k⟩, h3, ⟨o, z⟩, h4, u, h5, h6⟩ := h
    cases h6
    dsimp only at h4 h5
    have h5' := ensure_eq h5
    simp only [Bool.and_eq_true, beq_iff_eq] at h5'
    obtain ⟨⟨⟨⟨ha1, ha2⟩, rfl⟩, ho⟩, hz⟩ := h5'
    rw [MSV.mstore?_eq h1, MSV.mstore?_eq h2, MSV.letVar?_eq h3, MV.keccak?_eq h4,
      MV.lit?_eq ha1, MV.lit?_eq ha2, MV.lit?_eq ho, MV.lit?_eq hz]
    rfl
  · cases h

theorem exprOK_read {l : LocalLink} {e : MExpr} {ce : CExpr} (hl : l ∈ S.locals)
    (hfb : l.fb32 = false) (he : MV.read? e = some l.m) (hc : CV.var? ce = some l.c) :
    ExprOK X S [] e ce l.bits true := by
  rw [CV.var?_eq hc]
  refine exprOK_local hl hfb fun d => ?_
  rcases MV.read?_eq he with h | h <;> rw [h]
  · exact eval_localVar _
  · exact eval_param _

theorem chkKeyAtom_sound {env : Bool} {i : Nat} {ek : MExpr} {ck : CExpr} {b : Nat}
    (h : chkKeyAtom S env i ek ck = some b) : ExprOK X S [] ek ck b true := by
  unfold chkKeyAtom at h
  cases env
  · simp only [Bool.false_eq_true, ↓reduceIte, obind_eq_some] at h
    obtain ⟨l, hl, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he'
    exact exprOK_read (List.mem_of_getElem? hl) he'.1.1 he'.1.2 he'.2
  · simp only [↓reduceIte, obind_eq_some] at h
    obtain ⟨⟨c, w⟩, hl, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq] at he'
    rw [envMatch_eq he'.1.1, CV.var?_eq he'.1.2]
    exact exprOK_envLocal (List.mem_of_getElem? hl) he'.2

theorem chkKeyEnv_sound {w : EnvW} {ek : MExpr} {ck : CExpr} {b : Nat}
    (h : chkKeyEnv w ek ck = some b) : ExprOK X S [] ek ck b true := by
  simp only [chkKeyEnv, obind_eq_some] at h
  obtain ⟨u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  have hw := envOf?_ok he'.1
  have hni := envOf?_nonImm he'.1
  rw [envOf?_eq he'.1, cenvOf?_eq he'.2]
  exact exprOK_env hw hni

theorem keyLet_sound {atom : MExpr → CExpr → Option Nat}
    (ha : ∀ {e0 ck b}, atom e0 ck = some b → ExprOK X S [] e0 ck b true)
    {kpre : List MStmt} {ek : MExpr} {ck : CExpr}
    {b : Nat} (h : chkKey.keyLet S atom kpre ek ck = some b) : ExprOK X S kpre ek ck b true := by
  unfold chkKey.keyLet at h
  split at h
  · rename_i s
    simp only [obind_eq_some] at h
    obtain ⟨⟨t, e0⟩, hs, t', ht', u, he, hk⟩ := h
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq] at he'
    obtain ⟨rfl, hf⟩ := he'
    rw [MSV.letVar?_eq hs, MV.lvar?_eq ht']
    exact exprOK_let (pre := []) (ha hk) (not_mem_of_contains hf)
  · cases h

theorem chkKeyOps_sound {base : List MStmt → MExpr → CExpr → Option Nat}
    (ha : ∀ {kpre ek ck b}, base kpre ek ck = some b → ExprOK X S kpre ek ck b true) :
    ∀ {ops : List KOp} {kpre : List MStmt} {ek : MExpr} {ck : CExpr} {b : Nat},
      chkKeyOps S base ops kpre ek ck = some b → ExprOK X S kpre ek ck b true
  | [], _, _, _, _, h => ha h
  | .letT :: ops, kpre, ek, ck, b, h => by
      simp only [chkKeyOps, obind_eq_some] at h
      obtain ⟨last, hl, ⟨t, e0⟩, hs, t', ht', u, he, hk⟩ := h
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, beq_iff_eq] at he'
      obtain ⟨rfl, hf⟩ := he'
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      rw [List.dropLast_concat] at hk
      rw [MSV.letVar?_eq hs, MV.lvar?_eq ht']
      exact exprOK_let (chkKeyOps_sound ha hk) (not_mem_of_contains hf)
  | .mask :: ops, kpre, ek, ck, b, h => by
      simp only [chkKeyOps, obind_eq_some] at h
      obtain ⟨⟨e0, m⟩, hb, k, hk, n, hn, b', hs, u, he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [decide_eq_true_eq] at he'
      obtain ⟨rfl, hn256⟩ := maskBits?_eq hn
      rw [MV.bitAnd?_eq hb, MV.lit?_eq hk]
      exact exprOK_mask (chkKeyOps_sound ha hs) hn256 he'
  | .cleanup :: ops, kpre, ek, ck, b, h => by
      simp only [chkKeyOps, obind_eq_some] at h
      obtain ⟨⟨n, ck0⟩, hc, b', hs, u, he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
      rw [CV.cleanup?_eq hc]
      exact exprOK_cleanup (chkKeyOps_sound ha hs) he'.1.1 he'.1.2 he'.2
  | .castFit :: ops, kpre, ek, ck, b, h => by
      simp only [chkKeyOps, obind_eq_some] at h
      obtain ⟨⟨n, ck0⟩, hc, b', hs, u, he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
      rw [CV.uintCast?_eq hc]
      exact exprOK_castFit (chkKeyOps_sound ha hs) he'.1.1 he'.1.2 he'.2

theorem chkKey_sound : ∀ {k : KCert} {kpre : List MStmt} {ek : MExpr} {ck : CExpr} {b : Nat},
    chkKey S k kpre ek ck = some b → ExprOK X S kpre ek ck b true
  | .chain k ops, _, _, _, _, h => chkKeyOps_sound (fun h' => chkKey_sound (k := k) h') h
  | .loc i, _, _, _, _, h | .env i, _, _, _, _, h => by
      simp only [chkKey, obind_eq_some] at h
      obtain ⟨u, he, hk⟩ := h
      rw [List.isEmpty_iff.mp (ensure_eq he)]
      exact chkKeyAtom_sound hk
  | .envD w, _, _, _, _, h => by
      simp only [chkKey, obind_eq_some] at h
      obtain ⟨u, he, hk⟩ := h
      rw [List.isEmpty_iff.mp (ensure_eq he)]
      exact chkKeyEnv_sound hk
  | .constD i, _, _, _, _, h => by
      simp only [chkKey, obind_eq_some] at h
      obtain ⟨⟨m, w⟩, hc, u, he, hr⟩ := h
      cases hr
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he'
      obtain ⟨⟨⟨rfl, hm⟩, hck⟩, hw⟩ := he'
      rw [MV.lvar?_eq hm, cenvOf?_eq hck]
      exact exprOK_constEnv (List.mem_of_getElem? hc) hw (cenvOf?_nonImm hck)
  | .letLoc i, _, _, _, _, h | .letEnv i, _, _, _, _, h => keyLet_sound chkKeyAtom_sound h
  | .letEnvD w, _, _, _, _, h => keyLet_sound chkKeyEnv_sound h

theorem chkSlot_mapping_sound (hX : Conforms X st A) {nb : Nat} {s : SCert} {k : KCert}
    (ih_s : ∀ {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink} {lay : StorageLayout},
      chkSlot st A S s pre e ce = some (p, lay) → p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink} {lay : StorageLayout}
    (h : chkSlot st A S (.mapping nb s k) pre e ce = some (p, lay)) :
    p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay := by
  simp only [chkSlot, obind_eq_some] at h
  obtain ⟨⟨b, ck⟩, hbi, t, ht, ⟨ek, eb⟩, htail, bits, hkey, ⟨p', l1⟩, hs, ⟨kty, lay'⟩, hm,
    u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨hmap, hlen⟩, hkty⟩, hbits⟩, hsb⟩, hsk⟩, hfresh⟩ := he'
  obtain ⟨hp, ih⟩ := ih_s hs
  have hlay := mappingOf_eq hm
  simp only at hlay
  subst hlay
  have hpre : pre = pre.take nb ++ (pre.drop nb).take k.preLen ++
      mappingSlotTail t ek eb := by
    rw [← unMappingTail_eq htail, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  rw [hpre, CV.index?_eq hbi, MV.lvar?_eq ht]
  exact ⟨hp, slotOK_mapping ih (chkKey_sound hkey) hbits (keyTyOK_cases hkty) hsb (asgL_eq _ ▸ hsk)
    (not_mem_of_contains hfresh) (hX.keccak hmap)⟩

theorem fb32Key_sound {l : LocalLink} {letStep : Bool} {kpre : List MStmt} {ek : MExpr}
    (h : (if letStep then
        match kpre with
        | [s0] => match MSV.letVar? s0 with
            | some (t', e0) => MV.lvar? ek == some t' && MV.read? e0 == some l.m &&
                !(S.mnames.contains t')
            | none => false
        | _ => false
      else kpre.isEmpty && MV.read? ek == some l.m) = true) :
    ∀ d0 d rt, SRel X S d0 d rt →
      ∃ d', execStmtList X.oracle X.fields d kpre = .continue d' ∧ SRel X S d0 d' rt ∧
        evalExpr X.oracle X.fields d' ek = some (lookupValue d.bindings l.m) := by
  cases letStep with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨rfl, hm⟩ := h
      intro d0 d rt hR
      refine ⟨d, Proofs.ControlFlow.execStmtList_nil _ _ _, hR, ?_⟩
      rcases MV.read?_eq hm with h1 | h1 <;> rw [h1]
      · exact eval_localVar _
      · exact eval_param _
  | true =>
      simp only [↓reduceIte] at h
      cases kpre with
      | nil => cases h
      | cons s0 rest =>
          cases rest with
          | cons _ _ => cases h
          | nil =>
              dsimp only at h
              cases hl : MSV.letVar? s0 with
              | none => rw [hl] at h; cases h
              | some te =>
                  obtain ⟨t', e0⟩ := te
                  rw [hl] at h
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
                  obtain ⟨⟨ht', he0⟩, hfr⟩ := h
                  intro d0 d rt hR
                  have he : evalExpr X.oracle X.fields d e0 = some (lookupValue d.bindings l.m) := by
                    rcases MV.read?_eq he0 with h1 | h1 <;> rw [h1]
                    · exact eval_localVar _
                    · exact eval_param _
                  refine ⟨_, by rw [MSV.letVar?_eq hl, Proofs.ControlFlow.execStmtList_singleton,
                      exec_letVar he],
                    hR.bind _ (not_mem_of_contains (by simpa using hfr)), ?_⟩
                  rw [MV.lvar?_eq ht', eval_localVar, lookupValue_bindValue_eq]

theorem chkSlot_mappingFB32_sound (hX : Conforms X st A) {nb i : Nat} {s : SCert} {letStep : Bool}
    (ih_s : ∀ {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink} {lay : StorageLayout},
      chkSlot st A S s pre e ce = some (p, lay) → p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink} {lay : StorageLayout}
    (h : chkSlot st A S (.mappingFB32 nb s i letStep) pre e ce = some (p, lay)) :
    p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay := by
  simp only [chkSlot, obind_eq_some] at h
  obtain ⟨⟨b, ck⟩, hbi, t, ht, l, hl, ⟨ek, eb⟩, htail, ⟨p', l1⟩, hs, ⟨kty, lay'⟩, hm, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmap, hlen⟩, hfb⟩, hbits⟩, hck⟩, hkty⟩, hkey⟩, hsb⟩, hsk⟩, hfresh⟩ := he'
  obtain ⟨hp, ih⟩ := ih_s hs
  have hlay := mappingOf_eq hm
  simp only at hlay
  have hkty32 : kty = .fixedBytes 32 := by
    cases kty <;> try cases hkty
    split at hkty
    · assumption
    · cases hkty
  subst hkty32; subst hlay
  have hpre : pre = pre.take nb ++ (pre.drop nb).take (if letStep then 1 else 0) ++
      mappingSlotTail t ek eb := by
    rw [← unMappingTail_eq htail, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  have hkey' : (if letStep then
      match (pre.drop nb).take (if letStep then 1 else 0) with
      | [s0] => match MSV.letVar? s0 with
          | some (t', e0) => MV.lvar? ek == some t' && MV.read? e0 == some l.m &&
              !(S.mnames.contains t')
          | none => false
      | _ => false
    else ((pre.drop nb).take (if letStep then 1 else 0)).isEmpty && MV.read? ek == some l.m) = true := by
    cases letStep <;> simpa using hkey
  rw [hpre, CV.index?_eq hbi, CV.var?_eq hck, MV.lvar?_eq ht]
  exact ⟨hp, slotOK_mappingFB32 ih (List.mem_of_getElem? hl) hfb hbits (fb32Key_sound hkey')
    hsb (asgL_eq _ ▸ hsk) (not_mem_of_contains hfresh) (hX.keccak hmap)⟩

theorem chkSlot_fixedArrayConst_sound {nb : Nat} {s : SCert}
    (ih_s : ∀ {pre e ce p lay}, chkSlot st A S s pre e ce = some (p, lay) →
      p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink} {lay : StorageLayout}
    (h : chkSlot st A S (.fixedArrayConst nb s) pre e ce = some (p, lay)) :
    p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay := by
  simp only [chkSlot, obind_eq_some] at h
  obtain ⟨⟨b, ck⟩, hbi, k, hk, ts, hts, hrest⟩ := h
  cases hd : pre.drop nb with
  | nil => rw [hd] at hrest; cases hrest
  | cons s0 r0 =>
    cases r0 with
    | nil => rw [hd] at hrest; cases hrest
    | cons s1 r1 =>
      cases r1 with
      | nil => rw [hd] at hrest; cases hrest
      | cons s2 r2 =>
        cases r2 with
        | cons _ _ => rw [hd] at hrest; cases hrest
        | nil =>
          rw [hd] at hrest
          simp only [obind_eq_some] at hrest
          obtain ⟨⟨ti, ek⟩, hs0, ⟨cond, mt, me⟩, hs1, ⟨el, esz⟩, hltc, size, hsz, ⟨ts', eadd⟩, hs2,
            ⟨eb, eti⟩, hadd, ⟨p', lay0⟩, hs, ⟨sz', elay⟩, hfa, ⟨off, lay'⟩, hoff, u, he, hr⟩ := hrest
          cases hr; dsimp only at *
          have he' := ensure_eq he
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at he'
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hek⟩, hel⟩, rfl⟩, hp50⟩, rfl⟩, heti⟩, rfl⟩, rfl⟩, hlt⟩, hsz256⟩, hns⟩, hti⟩, htsf⟩ := he'
          have hlay0 : lay0 = .fixedArray sz' elay := by
            cases lay0 <;> simp at hfa; obtain ⟨rfl, rfl⟩ := hfa; rfl
          have hme : me = [.panicCode (.literal 50)] := by
            split at hp50
            · rfl
            · cases hp50
          obtain ⟨hp, ih⟩ := ih_s hs
          subst hlay0; subst hme
          have hpre : pre = pre.take nb ++ fixedArrayConstTail ti ts' off sz' eb := by
            conv_lhs => rw [← List.take_append_drop nb pre, hd]
            rw [fixedArrayConstTail, MSV.letVar?_eq hs0, MV.lit?_eq hek, MSV.ite?_eq hs1,
              MV.lt?_eq hltc, MV.lvar?_eq hel, MV.lit?_eq hsz, MSV.letVar?_eq hs2,
              MV.add?_eq hadd, MV.lvar?_eq heti]
          rw [hpre, CV.index?_eq hbi, CV.word?_eq hk, MV.lvar?_eq hts]
          exact ⟨hp, slotOK_fixedArrayConst ih (by omega) hsz256 hlt hoff hns
            (not_mem_of_contains hti) (not_mem_of_contains htsf)⟩

/-- **Soundness of the slot checker.** -/
theorem chkSlot_sound (hX : Conforms X st A) :
    ∀ (s : SCert) {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink}
      {lay : StorageLayout}, chkSlot st A S s pre e ce = some (p, lay) →
      p ∈ S.ptrs ∧ SlotOK X S pre e ce p lay
  | .root _, _, _, _, _, _, h => chkSlot_root_sound h
  | .member0 s, pre, e, ce, p, lay, h => by
      simp only [chkSlot, obind_eq_some] at h
      obtain ⟨⟨b, i⟩, hbi, ord, hord, ⟨p', l1⟩, hs, ⟨off, lay'⟩, hm, u, he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
      obtain ⟨rfl, hlt⟩ := he'
      obtain ⟨hp, ih⟩ := chkSlot_sound hX s hs
      obtain ⟨ls, rfl, hf⟩ := memberAt_eq hm
      rw [CV.index?_eq hbi, CV.word?_eq hord]
      exact ⟨hp, slotOK_member0 ih hlt hf⟩
  | .member s, pre, e, ce, p, lay, h => by
      simp only [chkSlot, obind_eq_some] at h
      obtain ⟨⟨b, i⟩, hbi, ord, hord, ⟨e', l⟩, hadd, n, hn, ⟨p', l1⟩, hs, ⟨off, lay'⟩, hm, u,
        he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
      obtain ⟨⟨rfl, hlt⟩, hoff⟩ := he'
      obtain ⟨hp, ih⟩ := chkSlot_sound hX s hs
      obtain ⟨ls, rfl, hf⟩ := memberAt_eq hm
      rw [CV.index?_eq hbi, CV.word?_eq hord, MV.add?_eq hadd, MV.lit?_eq hn]
      exact ⟨hp, slotOK_member ih hlt hoff hf⟩
  | .mapping _ s _, _, _, _, _, _, h => chkSlot_mapping_sound hX (chkSlot_sound hX s) h
  | .mappingFB32 _ s _ _, _, _, _, _, _, h => chkSlot_mappingFB32_sound hX (chkSlot_sound hX s) h
  | .letT s, pre, e, ce, p, lay, h => by
      simp only [chkSlot, obind_eq_some] at h
      obtain ⟨t, ht, last, hlast, ⟨t', e'⟩, hlv, u, he, hs⟩ := h
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, beq_iff_eq] at he'
      obtain ⟨rfl, hfr⟩ := he'
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
      simp only [List.dropLast_concat] at hs
      obtain ⟨hp, ih⟩ := chkSlot_sound hX s hs
      rw [MSV.letVar?_eq hlv, MV.lvar?_eq ht]
      exact ⟨hp, slotOK_letT ih (not_mem_of_contains hfr)⟩
  | .fixedArrayConst _ s, _, _, _, _, _, h => chkSlot_fixedArrayConst_sound (chkSlot_sound hX s) h

private theorem execStmtList_append_continue_inv {d d' : DenoteState} {a b : List MStmt}
    (hx : execStmtList X.oracle X.fields d (a ++ b) = .continue d') :
    ∃ d1, execStmtList X.oracle X.fields d a = .continue d1 ∧
      execStmtList X.oracle X.fields d1 b = .continue d' := by
  induction a generalizing d with
  | nil => exact ⟨d, rfl, hx⟩
  | cons s rest ih =>
    simp only [List.cons_append, Proofs.ControlFlow.execStmtList_cons] at hx ⊢
    cases h1 : execStmt X.oracle X.fields d s <;> simp only [h1] at hx <;> try cases hx
    exact ih hx

private theorem exec_mappingSlotTail_isMap {d d' : DenoteState} {t : String} {ek eb : MExpr} {s : Nat}
    (hmk : MappingKeccakAgrees X.oracle)
    (hx : execStmtList X.oracle X.fields d (mappingSlotTail t ek eb) = .continue d')
    (he : Denote.evalExpr X.oracle X.fields d' (.localVar t) = some s) :
    ∃ r k, r < 2 ^ 256 ∧ k < 2 ^ 256 ∧ s = mappingStorageSlot r k := by
  simp only [mappingSlotTail, Proofs.ControlFlow.execStmtList_cons,
    Proofs.ControlFlow.execStmtList_singleton, execStmt, eval_literal,
    wordNormalize_eq_of_lt (show 0 < 2 ^ 256 by decide),
    wordNormalize_eq_of_lt (show 32 < 2 ^ 256 by decide)] at hx
  cases hk : Denote.evalExpr X.oracle X.fields d ek with
  | none => simp [hk] at hx
  | some k =>
    simp only [hk] at hx
    cases hr : Denote.evalExpr X.oracle X.fields
        { d with world := d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat k) } eb with
    | none => simp [hr] at hx
    | some r =>
      simp only [hr] at hx
      let d2 : DenoteState :=
        { d with world := (d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat k)).writePhysicalMemoryValue 32 (Verity.Core.Uint256.ofNat r) }
      have hm := hmk d2.world.memory (k % 2 ^ 256) (r % 2 ^ 256)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (by rw [scratch_mem0]; rfl) (by rw [scratch_mem32]; rfl)
      have hke : Denote.evalExpr X.oracle X.fields d2 (.keccak256 (.literal 0) (.literal 64)) =
          some (mappingStorageSlot (r % 2 ^ 256) (k % 2 ^ 256)) := by
        rw [eval_keccak (eval_literal 0) (eval_literal 64),
          wordNormalize_eq_of_lt (show 0 < 2 ^ 256 by decide),
          wordNormalize_eq_of_lt (show 64 < 2 ^ 256 by decide), hm]
      dsimp only [d2] at hke; rw [hke] at hx; cases hx
      rw [eval_localVar, lookupValue_bindValue_eq] at he; cases he
      exact ⟨r % 2 ^ 256, k % 2 ^ 256, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), rfl⟩

/-- Any `SCert.isMap` slot evaluates to a `mappingStorageSlot`, hence is disjoint from `S.smallArr`. -/
theorem chkSlot_isMap_ne (hX : Conforms X st A) :
    ∀ (c : SCert) {pre : List MStmt} {e : MExpr} {ce : CExpr} {p : PtrLink} {lay : StorageLayout},
      c.isMap = true → chkSlot st A S c pre e ce = some (p, lay) →
      ∀ d0 d rt d' s, SRel X S d0 d rt →
        execStmtList X.oracle X.fields d pre = .continue d' →
        Denote.evalExpr X.oracle X.fields d' e = some s →
        ∀ s' ∈ S.smallArr, s' ≠ s
  | .letT c, pre, e, ce, p, lay, hm, h, d0, d, rt, d', s, hR, hx, he, s', hs' => by
      simp only [chkSlot, obind_eq_some] at h
      obtain ⟨t, ht, last, hlast, ⟨t', e'⟩, hlv, u, hen, hs⟩ := h
      have he' := ensure_eq hen; simp only [Bool.and_eq_true, beq_iff_eq] at he'
      obtain ⟨rfl, _⟩ := he'
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
      simp only [List.dropLast_concat] at hs
      rw [MSV.letVar?_eq hlv] at hx
      obtain ⟨d1, hx1, hx2⟩ := execStmtList_append_continue_inv hx
      simp only [Proofs.ControlFlow.execStmtList_singleton, execStmt] at hx2
      cases he1 : Denote.evalExpr X.oracle X.fields d1 e' with
      | none => simp [he1] at hx2
      | some v =>
        simp only [he1] at hx2; cases hx2
        rw [MV.lvar?_eq ht, eval_localVar, lookupValue_bindValue_eq] at he; cases he
        exact chkSlot_isMap_ne hX c hm hs d0 d rt d1 s hR hx1 he1 s' hs'
  | .mapping nb c k, pre, e, ce, p, lay, _, h, d0, d, rt, d', s, hR, hx, he, s', hs' => by
      simp only [chkSlot, obind_eq_some] at h
      obtain ⟨_, _, t, ht, ⟨ek, eb⟩, htail, _, _, _, _, _, _, _, hen, _⟩ := h
      have hmap : A.mappings = true := by
        have := ensure_eq hen; simp only [Bool.and_eq_true] at this; exact this.1.1.1.1.1.1
      rw [← List.take_append_drop (nb + k.preLen) pre, unMappingTail_eq htail] at hx
      obtain ⟨d1, _, hx2⟩ := execStmtList_append_continue_inv hx
      rw [MV.lvar?_eq ht] at he
      obtain ⟨r, k', hr, hk', rfl⟩ := exec_mappingSlotTail_isMap (hX.keccak hmap) hx2 he
      exact Ne.symm ((hR.smallArr s' hs').2.1 k' r hk' hr)
  | .mappingFB32 nb c i letStep, pre, e, ce, p, lay, _, h, d0, d, rt, d', s, hR, hx, he, s', hs' => by
      simp only [chkSlot, obind_eq_some] at h
      obtain ⟨_, _, t, ht, _, _, ⟨ek, eb⟩, htail, _, _, _, _, _, hen, _⟩ := h
      have hmap : A.mappings = true := by
        have := ensure_eq hen; simp only [Bool.and_eq_true] at this; exact this.1.1.1.1.1.1.1.1.1
      rw [← List.take_append_drop (nb + if letStep then 1 else 0) pre, unMappingTail_eq htail] at hx
      obtain ⟨d1, _, hx2⟩ := execStmtList_append_continue_inv hx
      rw [MV.lvar?_eq ht] at he
      obtain ⟨r, k', hr, hk', rfl⟩ := exec_mappingSlotTail_isMap (hX.keccak hmap) hx2 he
      exact Ne.symm ((hR.smallArr s' hs').2.1 k' r hk' hr)

end

/-! ## Expression checker -/

def isLt : BinaryOp → Bool | .lt => true | _ => false
def isGt : BinaryOp → Bool | .gt => true | _ => false
def isAdd : BinaryOp → Bool | .add => true | _ => false

theorem isLt_eq {op : BinaryOp} (h : isLt op = true) : op = .lt := by
  unfold isLt at h; split at h <;> simp_all
theorem isGt_eq {op : BinaryOp} (h : isGt op = true) : op = .gt := by
  unfold isGt at h; split at h <;> simp_all
theorem isAdd_eq {op : BinaryOp} (h : isAdd op = true) : op = .add := by
  unfold isAdd at h; split at h <;> simp_all

/-- The model's checked-add tail read backwards: the operands. -/
def unCheckedAddTail (t : String) (tail : List MStmt) : Option (MExpr × MExpr) :=
  match tail with
  | [s1, s2] => do
      let (t1, z) ← MSV.letVar? s1
      let (c, th, el) ← MSV.ite? s2
      match th, el with
      | [p], [asg] => do
          let (t2, sum) ← MSV.assignVar? asg
          let (a, b) ← MV.add? sum
          let (sum2, a2) ← MV.lt? c
          ensure (t1 == t && t2 == t && MV.lit? z == some 0 && MSV.isPanicOverflow p &&
            MV.mexprEq sum2 sum && MV.mexprEq a2 a)
          some (a, b)
      | _, _ => none
  | _ => none

/-- Peel the model's member mask (absent for a whole word). -/
def unMask (bytes : Nat) (e : MExpr) : Option MExpr :=
  if bytes = 32 then some e else
    match MV.bitAnd? e with
    | some (y, m) => if MV.lit? m == some (2 ^ (8 * bytes) - 1) then some y else none
    | none => none

/-- Peel the model's member shift (absent at byte offset 0). -/
def unShift (o : Nat) (y : MExpr) : Option MExpr :=
  if o = 0 then some y else
    match MV.shr? y with
    | some (a, x) => if MV.lit? a == some (8 * o) then some x else none
    | none => none

/-- Peel the model's raw-storage read. -/
def unRaw (raw : String) (x : MExpr) : Option MExpr :=
  match MV.rawRead? x with
  | some (f, i) => if f == raw then some i else none
  | none => none

/-- The model's read of a packed member, read backwards: the slot expression. -/
def unPackedRead (raw : String) (o bytes : Nat) (e : MExpr) : Option MExpr :=
  (unMask bytes e).bind fun y => (unShift o y).bind fun x => unRaw raw x

/-- An unsigned packed member layout. -/
def packedOf (lay : StorageLayout) : Option (Nat × Nat × Ty) :=
  match lay with
  | .packedScalar o b false ty => some (o, b, ty)
  | _ => none

/-- SolidCore's storage read of a lane at this type returns the lane. -/
def tyLaneOK : Ty → Nat → Bool
  | .uint256, _ => true
  | .address, b => decide (b ≤ 20)
  | _, _ => false

/-- A whole-word member layout read as a lane of this many bytes. -/
def scalarLaneOK : StorageLayout → Nat → Bool
  | .scalar .uint256, 32 => true
  | .scalar .address, 20 => true
  | _, _ => false

theorem scalarLaneOK_sound {lay : StorageLayout} {bytes : Nat} (h : scalarLaneOK lay bytes = true) :
    ∃ cty, lay = .scalar cty ∧ ((cty = Ty.uint256 ∧ bytes = 32) ∨ (cty = Ty.address ∧ bytes = 20)) := by
  unfold scalarLaneOK at h; split at h <;> simp_all

/-- A packed `bool` member at byte offset `o`. -/
def isBoolLane (lay : StorageLayout) (o : Nat) : Bool :=
  match lay with
  | .packedScalar o' 1 false .bool => o' == o
  | .scalar .bool => o == 0
  | _ => false

def isU256 : FieldType → Bool | .uint256 => true | _ => false

/-- The model's raw-storage carrier (`RawField`), as a Bool. -/
def rawFieldOk (fields : List Field) (raw : String) : Bool :=
  match findFieldWithResolvedSlot fields raw with
  | some (f, _) => isU256 f.ty && !f.isTransient
  | none => false

def isScalarU256 : Option StorageLayout → Bool | some (.scalar .uint256) => true | _ => false

/-- A top-level unpacked `uint256` state variable on both sides; returns its slot. -/
def scalarFieldOK (st : DStatic) (name : String) : Option Nat := do
  let (f, slot) ← findFieldWithResolvedSlot st.fields name
  let cf ← st.P.storageFields.find? (·.name == name)
  ensure (f.packedBits.isNone && !f.isTransient && decide (slot < 2 ^ 256) && cf.slot == slot &&
    isScalarU256 cf.layout? && !cf.transient && cf.packedOffset == 0 && cf.packedBytes == 32)
  some slot

/-- SolidCore's node of a checked tail, read backwards: the operands. -/
def TK.node? : TK → Nat → CExpr → Option (CExpr × CExpr)
  | .mul, _, ce => match CV.binary? ce with
      | some (.mul, a, b) => some (a, b) | _ => none
  | .div, _, ce => match CV.binary? ce with
      | some (.div, a, b) => some (a, b) | _ => none
  | .mod, _, ce => match CV.binary? ce with
      | some (.mod, a, b) => some (a, b) | _ => none
  | .addN, n, ce => match CV.cleanup? ce with
      | some (n', inner) => if n' == n then (match CV.binary? inner with
          | some (.add, a, b) => some (a, b) | _ => none) else none
      | none => none
  | .exp, _, ce => match CV.binary? ce with
      | some (.exp, a, b) => some (a, b) | _ => none

/-- The side conditions of a checked tail. -/
def TK.okB : TK → Bool → Nat → Nat → Nat → MExpr → CExpr → Bool
  | .mul, chk, _, _, _, _, _ => chk
  | .div, _, _, _, _, _, _ | .mod, _, _, _, _, _, _ => true
  | .addN, chk, n, bl, br, _, _ => chk && decide (0 < n) && decide (bl ≤ n) && decide (br ≤ n)
  | .exp, chk, K, _, _, el, a => chk && (match MV.lit? el, CV.word? a with
      | some B, some B' => B == B' && decide (1 < B) && decide (B < 2 ^ 256) &&
          decide (K < 2 ^ 256) && decide (B ^ K < 2 ^ 256) && decide (2 ^ 256 ≤ B ^ (K + 1))
      | _, _ => false)

/-- The result width of a checked tail. -/
def TK.bo : TK → Nat → Nat → Nat
  | .mul, _, _ | .exp, _, _ => 256
  | .div, _, bl | .mod, _, bl => bl
  | .addN, n, _ => n

/-- Check an expression slice; returns the width and the never-reverts flag. -/
def chkExpr (st : DStatic) (A : DAssume) (S : DScope) :
    ECert → List MStmt → MExpr → CExpr → Option (Nat × Bool)
  | .lit bits, pre, e, ce => do
      let n ← MV.lit? e
      let w ← CV.word? ce
      ensure (pre.isEmpty && n == w && decide (n < 2 ^ 256) && decide (n < 2 ^ bits))
      some (bits, true)
  | .local i, pre, e, ce => do
      let l ← S.locals[i]?
      ensure (pre.isEmpty && !l.fb32 && MV.read? e == some l.m && CV.var? ce == some l.c)
      some (l.bits, true)
  | .cleanup c, pre, e, ce => do
      let (n, ce') ← CV.cleanup? ce
      let (b, nr) ← chkExpr st A S c pre e ce'
      ensure (decide (0 < n) && decide (n ≤ 256) && decide (b ≤ n))
      some (b, nr)
  | .mask k c, pre, e, ce => do
      let (e', m) ← MV.bitAnd? e
      let n ← MV.lit? m
      let (b, nr) ← chkExpr st A S c pre e' ce
      ensure (n == 2 ^ k - 1 && decide (k ≤ 256) && decide (b ≤ k))
      some (b, nr)
  | .letT c, pre, e, ce => do
      let t ← MV.lvar? e
      let last ← pre.getLast?
      let (t', e') ← MSV.letVar? last
      let (b, nr) ← chkExpr st A S c pre.dropLast e' ce
      ensure (t == t' && !(S.mnames.contains t))
      some (b, nr)
  | .asgT c, pre, e, ce => do
      let t ← MV.lvar? e
      let last ← pre.getLast?
      let (t', e') ← MSV.assignVar? last
      let (b, nr) ← chkExpr st A S c pre.dropLast e' ce
      ensure (t == t' && !(S.mnames.contains t))
      some (b, nr)
  | .lt nl cl cr, pre, e, ce => do
      let (el, er) ← MV.lt? e
      let (op, a, b) ← CV.binary? ce
      let (bl, nl') ← chkExpr st A S cl (pre.take nl) el a
      let (br, nr') ← chkExpr st A S cr (pre.drop nl) er b
      ensure (isLt op && (nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (pre.drop nl)) el)
      some (1, nl' && nr')
  | .gt nl cl cr, pre, e, ce => do
      let (el, er) ← MV.gt? e
      let (op, a, b) ← CV.binary? ce
      let (bl, nl') ← chkExpr st A S cl (pre.take nl) el a
      let (br, nr') ← chkExpr st A S cr (pre.drop nl) er b
      ensure (isGt op && (nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (pre.drop nl)) el)
      some (1, nl' && nr')
  | .checkedAdd nl cl cr, pre, e, ce => do
      let t ← MV.lvar? e
      let (op, a, b) ← CV.binary? ce
      let (el, er) ← unCheckedAddTail t (pre.drop (pre.length - 2))
      let body := pre.take (pre.length - 2)
      let (bl, nl') ← chkExpr st A S cl (body.take nl) el a
      let (br, nr') ← chkExpr st A S cr (body.drop nl) er b
      ensure (isAdd op && (nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (body.drop nl)) el &&
        !(S.mnames.contains t) && exprOnlyEnvAndUnwrittenLocals [t] el &&
        exprOnlyEnvAndUnwrittenLocals [t] er && st.checked)
      some (256, false)
  | .storageField, pre, e, ce => do
      let f ← MV.storage? e
      let n ← CV.storageRef? ce
      let _ ← scalarFieldOK st f
      ensure (pre.isEmpty && f == n)
      some (256, true)
  | .packed raw o bytes sc, pre, e, ce => do
      let i ← unPackedRead raw o bytes e
      let _ ← CV.index? ce
      let (_, lay) ← chkSlot st A S sc pre i ce
      let (o', bytes', cty) ← packedOf lay
      ensure (o' == o && bytes' == bytes && tyLaneOK cty bytes && rawFieldOk st.fields raw &&
        decide (0 < bytes) && decide (o + bytes ≤ 32))
      some (8 * bytes, true)
  | .widen bits c, pre, e, ce => do
      let (b, nr) ← chkExpr st A S c pre e ce
      ensure (decide (b ≤ bits))
      some (bits, nr)
  | .notnot c, pre, e, ce => do
      let a ← MV.notnot? e
      let (b, nr) ← chkExpr st A S c pre a ce
      ensure (decide (b ≤ 1))
      some (b, nr)
  | .packedBool raw o sc, pre, e, ce => do
      let a ← MV.notnot? e
      let i ← unPackedRead raw o 1 a
      let _ ← CV.index? ce
      let (_, lay) ← chkSlot st A S sc pre i ce
      ensure (isBoolLane lay o && rawFieldOk st.fields raw && decide (o + 1 ≤ 32))
      some (1, true)
  | .cmp k nl cl cr, pre, e, ce => do
      let (el, er) ← cmpM? k e
      let (op, a, b) ← CV.binary? ce
      let (bl, nl') ← chkExpr st A S cl (pre.take nl) el a
      let (br, nr') ← chkExpr st A S cr (pre.drop nl) er b
      ensure (k.isOp op && (nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (pre.drop nl)) el)
      some (1, nl' && nr')
  | .checkedSub nl cl cr, pre, e, ce => do
      let t ← MV.lvar? e
      let (op, a, b) ← CV.binary? ce
      let (el, er) ← unCheckedSubTail t (pre.drop (pre.length - 2))
      let body := pre.take (pre.length - 2)
      let (bl, nl') ← chkExpr st A S cl (body.take nl) el a
      let (br, nr') ← chkExpr st A S cr (body.drop nl) er b
      ensure (isSub op && (nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (body.drop nl)) el &&
        !(S.mnames.contains t) && exprOnlyEnvAndUnwrittenLocals [t] el &&
        exprOnlyEnvAndUnwrittenLocals [t] er && st.checked)
      some (bl, false)
  | .scalarRead raw bytes sc, pre, e, ce => do
      let i ← unPackedRead raw 0 bytes e
      let _ ← CV.index? ce
      let (_, lay) ← chkSlot st A S sc pre i ce
      ensure (scalarLaneOK lay bytes && rawFieldOk st.fields raw)
      some (8 * bytes, true)
  | .env w, pre, e, ce => do
      ensure (pre.isEmpty && envOf? e == some w && cenvOf? ce == some w)
      some (w.bits, true)
  | .envLocal i, pre, e, ce => do
      let (c, w) ← S.envs[i]?
      ensure (pre.isEmpty && envMatch e w && CV.var? ce == some c && w.ok)
      some (w.bits, true)
  | .bit k nl cl cr, pre, e, ce => do
      let (el, er) ← bitM? k e
      let (op, a, b) ← CV.binary? ce
      let (bl, nl') ← chkExpr st A S cl (pre.take nl) el a
      let (br, nr') ← chkExpr st A S cr (pre.drop nl) er b
      ensure (k.isOp op && (nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (pre.drop nl)) el)
      some (k.bo bl br, nl' && nr')
  | .castFit c, pre, e, ce => do
      let (n, ce') ← CV.uintCast? ce
      let (b, nr) ← chkExpr st A S c pre e ce'
      ensure (decide (0 < n) && decide (n ≤ 256) && decide (b ≤ n))
      some (b, nr)
  | .castMask c, pre, e, ce => do
      let (n, ce') ← CV.uintCast? ce
      let (e', m) ← MV.bitAnd? e
      let k ← MV.lit? m
      let (b, nr) ← chkExpr st A S c pre e' ce'
      ensure (k == 2 ^ n - 1 && decide (0 < n) && decide (n ≤ 256) && decide (b ≤ 256))
      some (n, nr)
  | .immutable, pre, e, ce => do
      let n ← MV.immutable? e
      let n' ← CV.immutable? ce
      let ib ← A.imms.find? (·.1 == n)
      ensure (pre.isEmpty && n == n')
      some (ib.2, true)
  | .enumFit c, pre, e, ce => do
      let (k, ce') ← CV.enumConv? ce
      let (b, nr) ← chkExpr st A S c pre e ce'
      ensure (decide (k < 2 ^ 256) && decide (2 ^ b ≤ k + 1))
      some (b, nr)
  | .maskWord c, pre, e, ce => do
      let (e', m) ← MV.bitAnd? e
      let mask ← MV.lit? m
      let w ← CV.word? ce
      let (b, nr) ← chkExpr st A S c pre e' ce
      ensure (decide (b ≤ 256) && decide (w < 2 ^ 256) && decide (mask < 2 ^ 256) &&
        decide (w &&& mask = w))
      some (256, nr)
  | .ternaryConst c, pre, e, ce => do
      let (k, a, b) ← CV.ternaryW? ce
      let r ← chkExpr st A S c pre e (if k = 0 then b else a)
      ensure (decide (k < 2 ^ 256))
      some r
  | .arith k nl cl cr, pre, e, ce => do
      let (el, er) ← arM? k e
      let (op, a, b) ← CV.binary? ce
      let (bl, nl') ← chkExpr st A S cl (pre.take nl) el a
      let (br, nr') ← chkExpr st A S cr (pre.drop nl) er b
      ensure (k.isOp op && (!k.wraps || !st.checked) && (nl' || nr') && decide (bl ≤ 256) &&
        decide (br ≤ 256) && exprOnlyEnvAndUnwrittenLocals (asgL (pre.drop nl)) el)
      some (k.bo bl, nl' && nr')
  | .cleanupWrap c, pre, e, ce => do
      let (n, ce') ← CV.cleanup? ce
      let (e', m) ← MV.bitAnd? e
      let k ← MV.lit? m
      let (b, nr) ← chkExpr st A S c pre e' ce'
      ensure (k == 2 ^ n - 1 && decide (0 < n) && decide (n ≤ 256) && decide (b ≤ 256) &&
        !st.checked)
      some (n, nr)
  | .tail k nl cl cr, pre, e, ce => do
      let t ← MV.lvar? e
      let (el, er, p) ← unTail k t (pre.drop (pre.length - 2))
      let (a, b) ← k.node? p ce
      let body := pre.take (pre.length - 2)
      let (bl, nl') ← chkExpr st A S cl (body.take nl) el a
      let (br, nr') ← chkExpr st A S cr (body.drop nl) er b
      ensure ((nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (body.drop nl)) el &&
        !(S.mnames.contains t) && exprOnlyEnvAndUnwrittenLocals [t] el &&
        exprOnlyEnvAndUnwrittenLocals [t] er && k.okB st.checked p bl br el a)
      some (k.bo p bl, k == .mul && nl' && nr' && decide (bl + br ≤ 256))
  | .lnot c, pre, e, ce => do
      let ce' ← match ce with | .unary .logicalNot x => some x | _ => none
      let e' ← match e with
        | .logicalNot a => some a
        | .eq a (.literal 0) => some a
        | _ => none
      let (b, nr) ← chkExpr st A S c pre e' ce'
      ensure (decide (b ≤ 256))
      some (1, nr)
  | .neZeroBool c cz, pre, e, ce => do
      let (op, a, zr) ← CV.binary? ce
      let (b, nr) ← chkExpr st A S c pre e a
      let (bz, nrz) ← chkExpr st A S cz [] (.literal 0) zr
      ensure (CmpK.ne.isOp op && nr && nrz && decide (b ≤ 1) && decide (bz ≤ 1))
      some (1, true)
  | .notEq0Bool c, pre, e, ce => do
      let e' ← match e with
        | .logicalNot (.eq a (.literal 0)) => some a
        | .logicalNot (.logicalNot a) => some a
        | _ => none
      let (b, nr) ← chkExpr st A S c pre e' ce
      ensure (decide (b ≤ 1))
      some (1, nr)
  | .bitNot c, pre, e, ce => do
      let e' ← MV.bitNot? e
      let ce' ← CV.bitNot? ce
      let (b, nr) ← chkExpr st A S c pre e' ce'
      ensure (decide (b ≤ 256))
      some (256, nr)
  | .ternary cc ca cb, pre, e, ce => do
      let t ← MV.lvar? e
      let (c, a, b) ← CV.ternary? ce
      match pre.drop (pre.length - 2) with
      | [s0, s1] =>
          let (t0, z) ← MSV.letVar? s0
          let (ec, mt, me) ← MSV.ite? s1
          let lt ← mt.getLast?
          let le ← me.getLast?
          let (ta, ea) ← MSV.assignVar? lt
          let (tb, eb) ← MSV.assignVar? le
          let (bc, nc) ← chkExpr st A S cc (pre.take (pre.length - 2)) ec c
          let (ba, na) ← chkExpr st A S ca mt.dropLast ea a
          let (bb, nb) ← chkExpr st A S cb me.dropLast eb b
          ensure (t0 == t && MV.lit? z == some 0 && ta == t && tb == t &&
            decide (bc ≤ 256) && !(S.mnames.contains t) &&
            exprOnlyEnvAndUnwrittenLocals [t] ec)
          some (max ba bb, nc && na && nb)
      | _ => none
  | .blockTimestamp, pre, e, ce => do
      let u1 := match e with | .blockTimestamp => true | _ => false
      let u2 := match ce with | .env .blockTimestamp => true | _ => false
      ensure (pre.isEmpty && u1 && u2 && A.usesTime)
      some (256, true)
  | .shortCircuit isOr ca cb, pre, e, ce => do
      let r ← MV.lvar? e
      let (op, a, b) ← CV.binary? ce
      let opOk := match isOr, op with
        | false, .boolAnd | true, .boolOr => true
        | _, _ => false
      match pre.drop (pre.length - 3) with
      | [s0, s1, s2] =>
          let (c0, ea) ← MSV.letVar? s0
          let (r1, ec0) ← MSV.letVar? s1
          let (ec1, mt, me) ← MSV.ite? s2
          let br := if isOr then me else mt
          let sk := if isOr then mt else me
          let last ← br.getLast?
          let (r2, eb) ← MSV.assignVar? last
          let (ba, na) ← chkExpr st A S ca (pre.take (pre.length - 3)) ea a
          let (bb, nb) ← chkExpr st A S cb br.dropLast eb b
          ensure (opOk && r1 == r && r2 == r && MV.lvar? ec0 == some c0 &&
            MV.lvar? ec1 == some c0 && sk.isEmpty && ba == 1 && bb == 1 &&
            !(S.mnames.contains c0) && !(S.mnames.contains r))
          some (1, na && nb)
      | _ => none
  | .guardLt c, pre, e, ce => do
      let last ← pre.getLast?
      let (cond, mt, me) ← MSV.ite? last
      let (el, ek) ← MV.lt? cond
      let k ← MV.lit? ek
      let isPanic33 := match me with
        | [.panicCode (.literal 33)] => true
        | _ => false
      let (b, nr) ← chkExpr st A S c pre.dropLast e ce
      ensure (MV.mexprEq el e && mt.isEmpty && isPanic33 &&
        decide (2 ^ b ≤ k) && decide (k < 2 ^ 256))
      some (b, nr)
  | .immLocal i, pre, e, ce => do
      let (c, w) ← S.envs[i]?
      let n ← (match w with | .imm nm => some nm | _ => none)
      let (_, b) ← A.imms.find? (·.1 == n)
      ensure (pre.isEmpty && MV.immutable? e == some n && CV.var? ce == some c)
      some (b, true)
  | .arrayLen sc, pre, e, ce => do
      let (raw, es) ← MV.rawRead? e
      let cp ← match ce with | .length b => some b | _ => none
      let (p, lay) ← chkSlot st A S sc pre es cp
      let isDyn := match lay with | .dynamicArray _ => true | _ => false
      ensure (rawFieldOk st.fields raw && isDyn && S.ptrs.any (ptrEq p))
      some (256, false)
  | .dlet c, pre, e, ce => do
      let last ← pre.getLast?
      let (t, z) ← MSV.letVar? last
      let (b, nr) ← chkExpr st A S c pre.dropLast e ce
      ensure (MV.lit? z == some 0 && !(S.mnames.contains t) &&
        exprOnlyEnvAndUnwrittenLocals [t] e)
      some (b, nr)

end VeritySolidCore.Direct
