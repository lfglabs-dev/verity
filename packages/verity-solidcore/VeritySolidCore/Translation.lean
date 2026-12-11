import VeritySolidCore.Relations
import VeritySolidCore.Core.StorageSteps

/-!
# The translation τ and the correspondence relations (core fragment)

`DESIGN.md` §3 explains why the per-contract obligation is a *relation*
`ContractCorr S P` rather than the syntactic equation `τ(S) = P`: SolidCore's
lowering inserts administrative structure that has no SolAST counterpart
(per-parameter re-cleanup prologue, `skip`, nested scope blocks, idempotent
`uintCleanup` wrappers, getter functions, `__internal_*` duplicates, qualified
error aliases). τ below produces the *canonical* SolidCore term for a SolAST
term; the relations accept τ's output (`tauExpr_corr`) and also every lowering
variant that differs from it only administratively.

Storage (the central design point, `DESIGN.md` §3.2): SolAST addresses storage
by slot arithmetic (`topSlot c`, `mapIndex`, `structFieldSlot`, packed bits);
SolidCore by state-variable name plus an index path, resolved through the
layout `Context.storageFields`. The relations are parameterised by that layout
`L` (taken from the SolidCore contract) and require, per access, that the named
field realises exactly the SolAST slot and packing. Slot agreement is then a
semantic lemma about SolidCore's layout functions, not a syntactic equation.

Storage pointers (`DESIGN.md` §3.2, ERC-7201): SolAST inlines a namespaced-storage
getter to the constant `erc7201Root C` and addresses members by word offsets
(`structFieldSlot`) and mapping keys (`mapIndex`, oracle Keccak); SolidCore calls the
getter, binds the returned `Value.storageSlotRef C layout` to a local, and reads through
`Expr.index` chains whose struct steps are member *ordinals* resolved by the layout
cursor. `SlotCorr` relates the two paths constructor by constructor, with the
member-ordinal ↔ word-offset agreement as a side condition on the layout literal
(`StorageLayouts.fieldOffsetAndLayout?`, decided per struct).

Constructs not related here have a stubbed simulation lemma in
`VeritySolidCore.Stubs` and become a constructor below once that lemma is proved.
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel (ErrorDef PackedBits)
open SolidCore.Solidity.Source (StorageField StorageLayout CastKind StorageReadMode
  LValue FunctionTable)
open VeritySolidCore.Core (IsSlotGetter getterPrelude)

/-- SolidCore core expression / statement. -/
abbrev CExpr := SolidCore.Solidity.Source.Expr
abbrev CStmt := SolidCore.Solidity.Source.Stmt

/-- A storage layout: SolidCore's `Context.storageFields`. -/
abbrev Layout := List StorageField

/-- `f` is the field SolidCore resolves for `name` (`Context.storageField?` is a
    first-match `find?` on names). -/
def FieldFor (L : Layout) (name : String) (f : StorageField) : Prop :=
  L.find? (fun field => field.name == name) = some f

/-- `f` is an unpacked, persistent `uint256` scalar living at SolAST slot `c`. -/
structure ScalarU256At (f : StorageField) (c : SWord) : Prop where
  slot : f.slot = c.val
  layout : f.layout? = some (StorageLayout.scalar SolidCore.Solidity.Source.Ty.uint256)
  persistent : f.transient = false
  offset : f.packedOffset = 0
  width : f.packedBytes = 32

/-! ## Storage paths through bound pointers -/

/-- A mapping key: a local of a word type (SolidCore reads it bare). -/
inductive KeyCorr (Γ : TyEnv) : SolExpr → CExpr → SolType → Prop
  | var {x : String} {ty : SolType} (h : (x, ty) ∈ Γ.vars) (hty : isWordTy ty = true) :
      KeyCorr Γ (.var x ty) (.var x) ty

/-- `SlotCorr Γ p cp b lay`: the SolAST slot expression `p` and the SolidCore index chain
    `cp` (rooted at the pointer local of binding `b`) denote the same slot, and SolidCore's
    layout walk ends at `lay`. Struct steps relate SolAST's word offset `off` to the
    SolidCore member ordinal `ord` through the layout cursor; mapping steps relate the
    oracle slot to SolidCore's Keccak (`MappingSlotAgrees`, required by `Γ.mappings`). -/
inductive SlotCorr (Γ : TyEnv) : SolExpr → CExpr → PtrBinding → StorageLayout → Prop
  | root {b : PtrBinding} (hb : b ∈ Γ.ptrs) (sn : String) :
      SlotCorr Γ (.erc7201Root b.slot sn) (.var b.cname) b b.layout
  | rootVar {b : PtrBinding} {x : String} (hb : b ∈ Γ.ptrs) (hx : b.sname = some x)
      (sn : String) :
      SlotCorr Γ (.var x (.storagePtr sn)) (.var b.cname) b b.layout
  | field {p : SolExpr} {cp : CExpr} {b : PtrBinding} {ls : List StorageLayout}
      {ord off : Nat} {lay : StorageLayout} {ty : SolType}
      (h : SlotCorr Γ p cp b (.struct ls)) (hord : ord < 2 ^ 256)
      (hf : SolidCore.Solidity.Source.StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, lay)) :
      SlotCorr Γ (.structFieldSlot p off ty) (.index cp (.word ord)) b lay
  | map {p key : SolExpr} {cp ckey : CExpr} {b : PtrBinding} {kty vty : SolType}
      {ckty : SolidCore.Solidity.Source.Ty} {lay : StorageLayout}
      (h : SlotCorr Γ p cp b (.mapping ckty lay)) (hk : KeyCorr Γ key ckey kty)
      (hkty : cTy? kty = some ckty) (hm : Γ.mappings = true) :
      SlotCorr Γ (.mapIndex p key kty vty) (.index cp ckey) b lay

/-- Width of an unsigned packed member read at SolAST type `ty` (`bytes` bytes). -/
def laneFits : SolType → Nat → Bool
  | .uintN n, bytes => n == 8 * bytes
  | .address, bytes => bytes == 20
  | .bool, bytes => bytes == 1
  | _, _ => false

/-- The member a path ends at is read at SolAST type `ty` with packing `pb`: an unsigned
    packed lane (`(offset, width)` in bits ↔ bytes), or a whole `uint256` word. -/
inductive LeafRead : StorageLayout → Option PackedBits → SolType → Prop
  | packed {offB wB : Nat} {cty : SolidCore.Solidity.Source.Ty} {ty : SolType}
      {pb : PackedBits} (hty : cTy? ty = some cty) (hw : laneFits ty wB = true)
      (hfit : offB + wB ≤ 32) (hn : wB < 32)
      (hpb : pb = { offset := 8 * offB, width := 8 * wB }) :
      LeafRead (.packedScalar offB wB false cty) (some pb) ty
  | word : LeafRead (.packedScalar 0 32 false .uint256) none (.uintN 256)

/-! ## Expressions -/

/-- Expressions that cannot revert or touch state: literals, typed locals, top-level
    scalar storage reads, reads through bound storage pointers, and in-range
    cleanups of these. Indexed by the SolAST result type; a `uintN` atom is also a
    `uintM` atom for `N ≤ M` (implicit widening, `widen`). -/
inductive AtomCorr (L : Layout) (Γ : TyEnv) : SolExpr → CExpr → SolType → Prop
  | lit (w : SWord) : AtomCorr L Γ (.lit w (.uintN 256)) (.word w.val) (.uintN 256)
  | var {x : String} {ty : SolType} (h : (x, ty) ∈ Γ.vars) (hty : isWordTy ty = true) :
      AtomCorr L Γ (.var x ty) (.var x) ty
  | storageTop {c : SWord} {f : StorageField} (hf : FieldFor L f.name f)
      (hs : ScalarU256At f c) :
      AtomCorr L Γ (.storageRead (.topSlot c (.uintN 256)) none (.uintN 256))
        (.storageRead StorageReadMode.ref f.name []) (.uintN 256)
  | cleanup {e : SolExpr} {ce : CExpr} (h : AtomCorr L Γ e ce (.uintN 256)) :
      AtomCorr L Γ e (.castOp CastKind.uintCleanup 256 ce) (.uintN 256)
  | cleanupN {e : SolExpr} {ce : CExpr} {ty : SolType} {n : Nat} (h : AtomCorr L Γ e ce ty)
      (hty : isWordTy ty = true) (hn : wordBits ty ≤ n) (hn256 : n ≤ 256) :
      AtomCorr L Γ e (.castOp CastKind.uintCleanup n ce) ty
  | widen {e : SolExpr} {ce : CExpr} {n k : Nat} (h : AtomCorr L Γ e ce (.uintN n))
      (h0 : 0 < n) (hn : n ≤ k) (hk : k ≤ 256) :
      AtomCorr L Γ e ce (.uintN k)
  | pathRead {p : SolExpr} {cb ci : CExpr} {b : PtrBinding} {lay : StorageLayout}
      {pb : Option PackedBits} {ty : SolType}
      (h : SlotCorr Γ p (.index cb ci) b lay) (hl : LeafRead lay pb ty) :
      AtomCorr L Γ (.storageRead p pb ty) (.index cb ci) ty

/-- Core-fragment expressions: atoms, checked 256-bit addition of atoms, and
    unsigned comparison of atoms. Operands are atoms because SolAST evaluates
    binary operands left-to-right and SolidCore right-to-left (solc's order);
    the two agree whenever operands cannot revert (`DESIGN.md` §6, risk R1). -/
inductive ExprCorr (L : Layout) (Γ : TyEnv) : SolExpr → CExpr → SolType → Prop
  | atom {e : SolExpr} {ce : CExpr} {ty : SolType} (h : AtomCorr L Γ e ce ty) :
      ExprCorr L Γ e ce ty
  | add {a b : SolExpr} {ca cb : CExpr} (ha : AtomCorr L Γ a ca (.uintN 256))
      (hb : AtomCorr L Γ b cb (.uintN 256)) :
      ExprCorr L Γ (.binOp .add (.uintN 256) true a b)
        (.binary SolidCore.Solidity.Source.BinaryOp.add ca cb) (.uintN 256)
  | gt {a b : SolExpr} {ca cb : CExpr} {chk : Bool} (ha : AtomCorr L Γ a ca (.uintN 256))
      (hb : AtomCorr L Γ b cb (.uintN 256)) :
      ExprCorr L Γ (.binOp .gt (.uintN 256) chk a b)
        (.binary SolidCore.Solidity.Source.BinaryOp.gt ca cb) .bool
  | cleanup {e : SolExpr} {ce : CExpr} (h : ExprCorr L Γ e ce (.uintN 256)) :
      ExprCorr L Γ e (.castOp CastKind.uintCleanup 256 ce) (.uintN 256)

/-- Typed atom lists (returned values, at the function's return types). -/
inductive TAtomListCorr (L : Layout) (Γ : TyEnv) : List SolType → List SolExpr → List CExpr → Prop
  | nil : TAtomListCorr L Γ [] [] []
  | cons {ty : SolType} {tys : List SolType} {e : SolExpr} {ce : CExpr} {es : List SolExpr}
      {ces : List CExpr} (h : AtomCorr L Γ e ce ty) (hs : TAtomListCorr L Γ tys es ces) :
      TAtomListCorr L Γ (ty :: tys) (e :: es) (ce :: ces)

/-- Argument lists of `uint256` atoms. -/
inductive AtomListCorr (L : Layout) (Γ : TyEnv) : List SolExpr → List CExpr → Prop
  | nil : AtomListCorr L Γ [] []
  | cons {e : SolExpr} {ce : CExpr} {es : List SolExpr} {ces : List CExpr}
      (h : AtomCorr L Γ e ce (.uintN 256)) (hs : AtomListCorr L Γ es ces) :
      AtomListCorr L Γ (e :: es) (ce :: ces)

/-- Lists of core-fragment `uint256` expressions. Unlike atoms these may revert
    (checked `add`): used where SolAST and SolidCore evaluate the list at the same
    point and left to right (custom-error arguments of `require`). -/
inductive ExprListCorr (L : Layout) (Γ : TyEnv) : List SolExpr → List CExpr → Prop
  | nil : ExprListCorr L Γ [] []
  | cons {e : SolExpr} {ce : CExpr} {es : List SolExpr} {ces : List CExpr}
      (h : ExprCorr L Γ e ce (.uintN 256)) (hs : ExprListCorr L Γ es ces) :
      ExprListCorr L Γ (e :: es) (ce :: ces)

/-- The SolidCore right-hand side is a cast (so `Stmt.assign` takes its plain
    path: neither the bare-local alias path nor the storage deep-copy path). -/
def IsCast : CExpr → Prop
  | .castOp _ _ _ => True
  | _ => False

theorem IsCast.not_var {e : CExpr} (h : IsCast e) : ∀ x, e ≠ .var x := by
  intro x hx; subst hx; exact h

theorem IsCast.not_storageRead {e : CExpr} (h : IsCast e) : ∀ m n i, e ≠ .storageRead m n i := by
  intro m n i hx; subst hx; exact h

/-! ## Statements -/

mutual

/-- Statement correspondence. `errs` are the SolAST contract's error
    declarations (a custom-error revert must name a declared error with the
    right arity); `rets` are the enclosing function's return types (a `return`
    returns atoms of exactly these types, as solc's typechecker guarantees). -/
inductive StmtCorr (L : Layout) (Γ : TyEnv) (errs : List ErrorDef) (rets : List SolType) :
    SolStmt → CStmt → Prop
  | skip : StmtCorr L Γ errs rets .skip .skip
  | block {ss : List SolStmt} {css : List CStmt} (h : StmtListCorr L Γ errs rets ss css) :
      StmtCorr L Γ errs rets (.block ss) (.block css)
  | ifElse {c : SolExpr} {cc : CExpr} {t e : List SolStmt} {ct ce : CStmt}
      (hc : ExprCorr L Γ c cc .bool) (ht : BranchCorr L Γ errs rets t ct)
      (he : BranchCorr L Γ errs rets e ce) :
      StmtCorr L Γ errs rets (.ifStmt c t e) (.ifElse cc ct ce)
  | revertCustom {name : String} {args : List SolExpr} {cargs : List CExpr}
      (hDecl : ∃ d ∈ errs, d.name = name ∧ d.params.length = args.length)
      (h : AtomListCorr L Γ args cargs) :
      StmtCorr L Γ errs rets (.revertError name args) (.revert name cargs)
  | requireCustom {cond : SolExpr} {cc : CExpr} {name : String} {args : List SolExpr}
      {cargs : List CExpr} (hc : ExprCorr L Γ cond cc .bool)
      (hDecl : ∃ d ∈ errs, d.name = name ∧ d.params.length = args.length)
      (h : ExprListCorr L Γ args cargs) :
      StmtCorr L Γ errs rets (.reqError cond name args) (.requireCustom cc name cargs)
  | assertStmt {cond : SolExpr} {cc : CExpr} (hc : ExprCorr L Γ cond cc .bool) :
      StmtCorr L Γ errs rets (.assertStmt cond) (.assertStmt cc)
  | storeTop {c : SWord} {f : StorageField} {rhs : SolExpr} {crhs : CExpr}
      (hf : FieldFor L f.name f) (hs : ScalarU256At f c)
      (h : ExprCorr L Γ rhs crhs (.uintN 256)) (hCast : IsCast crhs) :
      StmtCorr L Γ errs rets (.storageWrite (.topSlot c (.uintN 256)) none (.uintN 256) rhs)
        (.assign (LValue.storage f.name) crhs)
  | returnValues {vals : List SolExpr} {cvals : List CExpr}
      (h : TAtomListCorr L Γ rets vals cvals) :
      StmtCorr L Γ errs rets (.returnStmts vals) (.returnValues cvals)

/-- Statement-list correspondence; SolidCore may interleave `skip`s. -/
inductive StmtListCorr (L : Layout) (Γ : TyEnv) (errs : List ErrorDef) (rets : List SolType) :
    List SolStmt → List CStmt → Prop
  | nil : StmtListCorr L Γ errs rets [] []
  | cons {s : SolStmt} {ss : List SolStmt} {cs : CStmt} {css : List CStmt}
      (h : StmtCorr L Γ errs rets s cs) (hs : StmtListCorr L Γ errs rets ss css) :
      StmtListCorr L Γ errs rets (s :: ss) (cs :: css)
  | skipC {ss : List SolStmt} {css : List CStmt} (hs : StmtListCorr L Γ errs rets ss css) :
      StmtListCorr L Γ errs rets ss (.skip :: css)

/-- An `if` branch: SolAST keeps a statement list; SolidCore keeps one statement
    (`skip` for an empty branch, the statement itself for a brace-less branch, a
    `block` otherwise). -/
inductive BranchCorr (L : Layout) (Γ : TyEnv) (errs : List ErrorDef) (rets : List SolType) :
    List SolStmt → CStmt → Prop
  | empty : BranchCorr L Γ errs rets [] .skip
  | single {s : SolStmt} {cs : CStmt} (h : StmtCorr L Γ errs rets s cs) :
      BranchCorr L Γ errs rets [s] cs
  | block {ss : List SolStmt} {css : List CStmt} (h : StmtListCorr L Γ errs rets ss css) :
      BranchCorr L Γ errs rets ss (.block css)

end

/-! ## Functions -/

/-- Parameter types of the fragment: `uint256` and `address`. -/
def isParamTy : SolType → Bool
  | .uintN 256 | .address => true
  | _ => false

/-- SolidCore's declaration type of a fragment parameter. -/
def paramCTy : SolType → SolidCore.Solidity.Source.Ty
  | .address => .address
  | _ => .uint256

/-- SolidCore's declaration type of a word type (total; `uint256` outside word types). -/
def cTyD (ty : SolType) : SolidCore.Solidity.Source.Ty := (cTy? ty).getD .uint256

/-- SolidCore's lowering re-cleans every `uint256` value parameter on entry
    (`v := uintCleanup 256 v`, a no-op) and emits `skip` for an `address` one
    (its ABI cleanup is `AbiCleanup.none`). -/
def paramPrologueStmt (p : SolParam) : CStmt :=
  match p.ty with
  | .address => .skip
  | _ => .assign (LValue.var p.name) (.castOp CastKind.uintCleanup 256 (.var p.name))

def ParamPrologue (ps : List SolParam) : List CStmt := ps.map paramPrologueStmt

/-- The ERC-7201 getter calls at the start of a body. SolAST inlined each getter: either
    to nothing (the root constant appears in later paths) or to a `storagePtr` local
    declaration. `ns` collects the SolidCore locals the calls bind. -/
inductive PreludeCorr (table : FunctionTable) :
    List PtrBinding → List SolStmt → List CStmt → List String → Prop
  | nil : PreludeCorr table [] [] [] []
  | inlined {b : PtrBinding} {g r : String} {G : SolidCore.Solidity.Source.InternalFunction}
      {bs : List PtrBinding} {ss : List SolStmt} {css : List CStmt} {ns : List String}
      (hs : b.sname = none) (hg : table.lookup? g = some G)
      (hG : IsSlotGetter G b.slot.val b.layout) (hrest : PreludeCorr table bs ss css ns) :
      PreludeCorr table (b :: bs) ss (getterPrelude g r b.cname ++ css) (r :: b.cname :: ns)
  | declared {b : PtrBinding} {x sty sty' g r : String}
      {G : SolidCore.Solidity.Source.InternalFunction} {bs : List PtrBinding}
      {ss : List SolStmt} {css : List CStmt} {ns : List String}
      (hs : b.sname = some x) (hg : table.lookup? g = some G)
      (hG : IsSlotGetter G b.slot.val b.layout) (hrest : PreludeCorr table bs ss css ns) :
      PreludeCorr table (b :: bs)
        (.declLocal x (.storagePtr sty) (some (.erc7201Root b.slot sty')) :: ss)
        (getterPrelude g r b.cname ++ css) (r :: b.cname :: ns)

/-- SolAST locals the prelude declares. -/
def PtrBinding.snames (bs : List PtrBinding) : List String := bs.filterMap (·.sname)

/-- Function correspondence for external functions without modifiers, with
    `uint256`/`address` parameters, word-typed unnamed returns, and ERC-7201 getter
    calls at the start of the body. `m` says whether mapping reads are related. -/
structure FnCorr (L : Layout) (table : FunctionTable) (m : Bool) (errs : List ErrorDef)
    (fn : SolFunction) (cfn : SolidCore.Solidity.Source.FunctionDef) : Prop where
  noModifiers : fn.modifiers = []
  payable : cfn.payable = fn.isPayable
  params : cfn.params = fn.params.map (fun p => { name := p.name, ty := paramCTy p.ty })
  paramTys : ∀ p ∈ fn.params, isParamTy p.ty = true
  paramsNamed : ∀ p ∈ fn.params, p.name ≠ ""
  paramsNodup : (fn.params.map (·.name)).Nodup
  retsUnnamed : ∀ r ∈ fn.returns, r.name = ""
  retTys : ∀ r ∈ fn.returns, isWordTy r.ty = true
  cReturns : cfn.returns.map (·.ty) = fn.returns.map (fun r => cTyD r.ty)
  cRetsRef : ∀ b ∈ cfn.returns, b.isStorageRef = false
  cRetsFresh : (cfn.returns.map (·.name) ++ fn.params.map (·.name)).Nodup
  body : ∃ ptrs sdecls cprel ns sbody cbody,
    PreludeCorr table ptrs sdecls cprel ns ∧
    (ns ++ fn.params.map (·.name)).Nodup ∧
    (PtrBinding.snames ptrs ++ fn.params.map (·.name)).Nodup ∧
    fn.body = sdecls ++ sbody ∧
    cfn.body = .block (ParamPrologue fn.params ++ [.skip, .block (cprel ++ cbody)]) ∧
    StmtListCorr L (TyEnv.mk (fn.params.map (fun p => (p.name, p.ty))) ptrs m) errs
      (fn.returns.map (·.ty)) sbody cbody

/-! ## τ: the canonical translation of the core fragment -/

/-- Canonical SolidCore expression for a core-fragment SolAST expression.
    `L` supplies the storage field realising a top-level slot. -/
def tauAtom (L : Layout) : SolExpr → Option CExpr
  | .lit w (.uintN 256) => some (.word w.val)
  | .var x (.uintN 256) => some (.var x)
  | .storageRead (.topSlot c (.uintN 256)) none (.uintN 256) =>
      (L.find? (fun f => f.slot == c.val)).map fun f => .storageRead StorageReadMode.ref f.name []
  | _ => none

/-- Canonical translation of core-fragment expressions. -/
def tauExpr (L : Layout) : SolExpr → Option CExpr
  | .binOp .add (.uintN 256) true a b => do
      pure (.binary SolidCore.Solidity.Source.BinaryOp.add (← tauAtom L a) (← tauAtom L b))
  | .binOp .gt (.uintN 256) _ a b => do
      pure (.binary SolidCore.Solidity.Source.BinaryOp.gt (← tauAtom L a) (← tauAtom L b))
  | e => tauAtom L e

/-- τ on literals and locals is accepted by the relation (the storage case needs
    the layout side conditions of `AtomCorr.storageTop`, checked per field). -/
theorem tauAtom_corr_lit (L : Layout) (Γ : TyEnv) (w : SWord) :
    ∃ ce, tauAtom L (.lit w (.uintN 256)) = some ce ∧
      AtomCorr L Γ (.lit w (.uintN 256)) ce (.uintN 256) :=
  ⟨_, rfl, .lit w⟩

theorem tauAtom_corr_var (L : Layout) {Γ : TyEnv} {x : String}
    (h : (x, SolType.uintN 256) ∈ Γ.vars) :
    ∃ ce, tauAtom L (.var x (.uintN 256)) = some ce ∧
      AtomCorr L Γ (.var x (.uintN 256)) ce (.uintN 256) :=
  ⟨_, rfl, .var h rfl⟩

end VeritySolidCore.Bridge
