import Compiler.Proofs.SolidityImport.SolAST.Syntax
import Verity.Core.Model.Types

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST

open Compiler.CompilationModel (Expr Stmt)

/-!
# Stage 3 Certificate AST (`CertTypes`)

Pure-data, zero-proof certificate types shared between:
- **WP-3A** (`ReifyJson.lean`, `CertGen.lean`): untrusted `solc 0.8.35 --standard-json`
  reifier and certificate + trust-manifest generator.
- **WP-3B** (`CertChecker.lean`, `CertSound.lean`, `Compose.lean`): kernel-checked
  certificate validator (`verifySolAstCert`), soundness theorem
  (`verifySolAstCert_sound`), and invariant lifting (`denote_invariant_lifts_to_solAST`).

`ExprCert`, `ExprCertList`, and `StmtCert` are mutually inductive without nested
lists so structural recursion and `BEq`/`Repr` work cleanly in both the checker
and soundness proof. Every `.assumedExpr` / `.assumedStmt` rule carries an
explicit `AssumedTag` and is accepted by `verifySolAstCert` ONLY on genuine
`SolExpr.assumedExpr` / `SolStmt.assumedStmt` nodes (never on core Solidity nodes).
-/

mutual

/-- Certificate witnessing equivalence between a `SolExpr` and a Verity
    `(preStmts : List Stmt, expr : Expr)` (or multi-word `List Expr`) lowering slice. -/
inductive ExprCert where
  | lit
  | var (verName : String) (cleaned : Bool := false)
  | immutable (cleaned : Bool := false)
  | env
  | erc7201Root
  | topSlot
  | structFieldSlot (baseCert : ExprCert) (explicitAddZero : Bool := false)
  | mapIndex (baseCert keyCert : ExprCert) (slotTmp : String)
      (baseCaptureTmp : Option String := none)
  | storageReadUnpacked (slotCert : ExprCert) (cleaned : Bool := false)
  | storageReadPacked (slotCert : ExprCert) (offsetZeroSimplified : Bool := false)
  | directStorageRead (fieldName : String)
  | unOpPure (argCert : ExprCert)
  | unOpCheckedNeg (argCert : ExprCert) (destTmp : String)
  | binOpPure (lhsCert rhsCert : ExprCert)
  | binOpCheckedArith (lhsCert rhsCert : ExprCert) (destTmp : String)
      (auxTmp : Option String := none)
  | binOpShortCircuit (lhsCert rhsCert : ExprCert) (destTmp : String)
  | castScalar (argCert : ExprCert)
  | castEnum (argCert : ExprCert) (destTmp : Option String := none)
  | condPure (condCert thenCert elseCert : ExprCert)
  | condBranch (condCert thenCert elseCert : ExprCert) (destTmp : String)
  | internalCall (argCerts : ExprCertList)
      (calleeParamVerNames : List String)
      (calleeRetVerNames : List String)
      (bodyCert : StmtCert)
  | assumedExpr (tag : AssumedTag) (argCerts : ExprCertList)
      (vPre : List Stmt) (vExprs : List Expr)
  | withDeadTempLet (tmpName : String) (rhs : Expr) (inner : ExprCert)
  /-- A call the model inlined: `inner` certifies the call inlined on the SolAST side
      (`Inline.inlineCallee`). -/
  | inlinedCall (inner : ExprCert)
  /-- A model value cleaned again at a type its SolAST expression is always clean at. -/
  | cleaned (ty : SolType) (inner : ExprCert)
  deriving Repr

/-- Plain inductive list of `ExprCert` (avoids nested-inductive recursion issues). -/
inductive ExprCertList where
  | nil
  | cons (hd : ExprCert) (tl : ExprCertList)
  deriving Repr

/-- Certificate witnessing equivalence between a `List SolStmt` and a Verity
    `List Stmt` slice. -/
inductive StmtCert where
  | nil
  | seq (headCert tailCert : StmtCert)
  | skip
  | block (inner : StmtCert)
  | uncheckedBlock (inner : StmtCert)
  | declLocalNone (verName : String)
  | declLocalSome (verName : String) (initCert : ExprCert)
  | assignLocal (verName : String) (rhsCert : ExprCert)
  | assignTuple (verNames : List (Option String)) (rhsCert : ExprCert)
  | storageWriteUnpacked (slotCert valCert : ExprCert)
  | storageWritePacked (slotCert valCert : ExprCert)
      (slotTmp curTmp : String) (offsetZeroSimplified : Bool := false)
  /-- A write to a top-level storage variable that the model addresses by field name
      (`Stmt.setStorage fieldName v`) instead of through the raw-storage carrier. -/
  | directStorageWrite (fieldName : String) (valCert : ExprCert)
  | ifStmt (condCert : ExprCert) (thenCert elseCert : StmtCert)
  | reqString (condCert : ExprCert)
  /-- `require(c)` (no message) against the model's `if c {} else revert(0, 0)`. -/
  | reqEmptyIte (condCert : ExprCert)
  /-- `revert()` against the model's `revert(0, 0)`. -/
  | revertEmpty
  | reqErrorIte (condCert : ExprCert) (argCerts : ExprCertList)
  | reqErrorDirect (condCert : ExprCert) (argCerts : ExprCertList)
  | revertError (argCerts : ExprCertList)
  | assertStmt (condCert : ExprCert)
  | emitEvent (argCerts : ExprCertList)
  | exprStmt (exprCert : ExprCert)
  | returnEmptyStop
  | returnEmptyValues
  | returnSingle (valCert : ExprCert)
  | returnSingleValues (valCert : ExprCert)
  | returnMultiValues (valCerts : ExprCertList)
  | modifierWrap (prefixCert innerCert suffixCert : StmtCert)
  | deadTempLet (tmpName : String) (rhs : Expr) (rest : StmtCert)
  | deadTempAssign (tmpName : String) (rhs : Expr) (rest : StmtCert)
  | assumedStmt (tag : AssumedTag) (argCerts : ExprCertList)
      (outLocalMap : List (String × String)) (vBody : List Stmt)
  /-- A void call the model inlined: `inner` certifies the callee's statements inlined on the
      SolAST side (`Inline.substStmts`). -/
  | inlinedVoidCall (inner : StmtCert)
  deriving Repr

end

namespace ExprCertList

def ofList : List ExprCert → ExprCertList
  | [] => .nil
  | c :: cs => .cons c (ofList cs)

def toList : ExprCertList → List ExprCert
  | .nil => []
  | .cons c cs => c :: toList cs

def length : ExprCertList → Nat
  | .nil => 0
  | .cons _ cs => 1 + cs.length

@[simp] theorem toList_ofList (cs : List ExprCert) :
    (ofList cs).toList = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ofList, toList, ih]

@[simp] theorem length_ofList (cs : List ExprCert) :
    (ofList cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ofList, length, ih, Nat.add_comm]

end ExprCertList

/-! ## Function & Contract Certificates and Machine-Checked Trust Manifest -/

/-- Function-level equivalence certificate tying a `SolFunction` to its
    imported Verity `FunctionSpec` under explicit finite fuel and audited
    assumed leaves. -/
structure FnCert where
  fnName : String
  fuel : Nat
  rawStorageField : String := "_verity_raw_storage"
  hasNonpayableGuard : Bool := false
  /-- The model body has no `msg.value` guard because the model's dispatcher rejects a
      nonzero call value for a nonpayable `FunctionSpec` (`isPayable = false`); the
      soundness theorem then assumes `msg.value = 0` for this entry point. -/
  callvalueInDispatcher : Bool := false
  /-- The model body starts with the importer's entry prologue (free-memory-pointer store
      and calldata range checks of narrow parameters), discharged by the entry hypotheses. -/
  entryPrologue : Bool := false
  /-- Parameters read raw: the SolAST body is checked with these parameters read at `uint256`
      (`Retype`), which `Retype.evalEntry_retype` proves equal to the original function. -/
  rawParams : List String := []
  /-- Also fold struct fields at constant slots (`Retype.foldField`) before checking. -/
  foldSlots : Bool := false
  paramBindings : List (String × String) := []
  bodyCert : StmtCert
  assumedTags : List AssumedTag := []
  deriving Repr

/-- Contract-level certificate bundle covering a set of external entry points. -/
structure ContractCert where
  contractName : String
  solcVersion : String := "0.8.35"
  fnCerts : List FnCert := []
  deriving Repr

/-- Audit summary entry for a single function in `TRUST_MANIFEST.md`. -/
structure TrustManifestEntry where
  fnName : String
  status : Compiler.ProofStatus
  totalNodes : Nat
  provedNodes : Nat
  assumedTags : List AssumedTag := []
  deriving Repr, BEq

/-! ## Assumed-Tag Extraction (Shared by Generator and Kernel Checker) -/

mutual

def collectAssumedTagsExpr : ExprCert → List AssumedTag
  | .lit | .var _ _ | .immutable _ | .env | .erc7201Root | .topSlot
  | .directStorageRead _ => []
  | .structFieldSlot b _ => collectAssumedTagsExpr b
  | .mapIndex b k _ _ => collectAssumedTagsExpr b ++ collectAssumedTagsExpr k
  | .storageReadUnpacked s _ => collectAssumedTagsExpr s
  | .storageReadPacked s _ => collectAssumedTagsExpr s
  | .unOpPure a => collectAssumedTagsExpr a
  | .unOpCheckedNeg a _ => collectAssumedTagsExpr a
  | .binOpPure l r => collectAssumedTagsExpr l ++ collectAssumedTagsExpr r
  | .binOpCheckedArith l r _ _ => collectAssumedTagsExpr l ++ collectAssumedTagsExpr r
  | .binOpShortCircuit l r _ => collectAssumedTagsExpr l ++ collectAssumedTagsExpr r
  | .castScalar a => collectAssumedTagsExpr a
  | .castEnum a _ => collectAssumedTagsExpr a
  | .condPure c t e =>
      collectAssumedTagsExpr c ++ collectAssumedTagsExpr t ++ collectAssumedTagsExpr e
  | .condBranch c t e _ =>
      collectAssumedTagsExpr c ++ collectAssumedTagsExpr t ++ collectAssumedTagsExpr e
  | .internalCall args _ _ body =>
      collectAssumedTagsExprList args ++ collectAssumedTagsStmt body
  | .assumedExpr tag args _ _ => tag :: collectAssumedTagsExprList args
  | .withDeadTempLet _ _ inner => collectAssumedTagsExpr inner
  | .inlinedCall inner | .cleaned _ inner => collectAssumedTagsExpr inner

def collectAssumedTagsExprList : ExprCertList → List AssumedTag
  | .nil => []
  | .cons hd tl => collectAssumedTagsExpr hd ++ collectAssumedTagsExprList tl

def collectAssumedTagsStmt : StmtCert → List AssumedTag
  | .nil | .skip | .declLocalNone _ | .returnEmptyStop | .returnEmptyValues | .revertEmpty => []
  | .seq c1 c2 => collectAssumedTagsStmt c1 ++ collectAssumedTagsStmt c2
  | .block inner | .uncheckedBlock inner => collectAssumedTagsStmt inner
  | .declLocalSome _ e | .assignLocal _ e | .assignTuple _ e
  | .reqString e | .reqEmptyIte e | .assertStmt e | .exprStmt e
  | .returnSingle e | .returnSingleValues e => collectAssumedTagsExpr e
  | .storageWriteUnpacked s v | .storageWritePacked s v _ _ _ =>
      collectAssumedTagsExpr s ++ collectAssumedTagsExpr v
  | .directStorageWrite _ v => collectAssumedTagsExpr v
  | .ifStmt c t e =>
      collectAssumedTagsExpr c ++ collectAssumedTagsStmt t ++ collectAssumedTagsStmt e
  | .reqErrorIte c args | .reqErrorDirect c args =>
      collectAssumedTagsExpr c ++ collectAssumedTagsExprList args
  | .revertError args | .emitEvent args | .returnMultiValues args =>
      collectAssumedTagsExprList args
  | .modifierWrap p i s =>
      collectAssumedTagsStmt p ++ collectAssumedTagsStmt i ++ collectAssumedTagsStmt s
  | .deadTempLet _ _ rest | .deadTempAssign _ _ rest => collectAssumedTagsStmt rest
  | .assumedStmt tag args _ _ => tag :: collectAssumedTagsExprList args
  | .inlinedVoidCall inner => collectAssumedTagsStmt inner

end

/-- Exact `ProofStatus` of a function certificate (`.proved` iff zero assumed leaves). -/
def FnCert.proofStatus (fc : FnCert) : Compiler.ProofStatus :=
  if fc.assumedTags.isEmpty then .proved else .assumed

/- Exact list of `AssumedTag`s occurring in a `SolExpr` / `SolStmt` AST. -/
mutual

def solExprAssumedTags : SolExpr → List AssumedTag
  | .lit _ _ | .var _ _ | .immutable _ _ | .env _
  | .erc7201Root _ _ | .topSlot _ _ => []
  | .mapIndex b k _ _ => solExprAssumedTags b ++ solExprAssumedTags k
  | .structFieldSlot b _ _ => solExprAssumedTags b
  | .storageRead s _ _ => solExprAssumedTags s
  | .unOp _ _ _ a => solExprAssumedTags a
  | .binOp _ _ _ l r => solExprAssumedTags l ++ solExprAssumedTags r
  | .cast _ _ a => solExprAssumedTags a
  | .cond c t f => solExprAssumedTags c ++ solExprAssumedTags t ++ solExprAssumedTags f
  | .internalCall _ args _ => solExprListAssumedTags args
  | .assumedExpr tag args _ => tag :: solExprListAssumedTags args

def solExprListAssumedTags : List SolExpr → List AssumedTag
  | [] => []
  | e :: rest => solExprAssumedTags e ++ solExprListAssumedTags rest

end

mutual

def solStmtAssumedTags : SolStmt → List AssumedTag
  | .skip | .declLocal _ _ none | .placeholder => []
  | .block ss | .uncheckedBlock ss => solStmtListAssumedTags ss
  | .declLocal _ _ (some e) | .assignLocal _ _ e | .assignTuple _ e
  | .reqString e _ | .reqEmpty e | .assertStmt e | .exprStmt e => solExprAssumedTags e
  | .storageWrite s _ _ v => solExprAssumedTags s ++ solExprAssumedTags v
  | .ifStmt c t e =>
      solExprAssumedTags c ++ solStmtListAssumedTags t ++ solStmtListAssumedTags e
  | .reqError c _ args => solExprAssumedTags c ++ solExprListAssumedTags args
  | .revertError _ args | .emitEvent _ args | .returnStmts args =>
      solExprListAssumedTags args
  | .assumedStmt tag args _ => tag :: solExprListAssumedTags args
  | .extCall _ _ t args => solExprAssumedTags t ++ solExprListAssumedTags args

def solStmtListAssumedTags : List SolStmt → List AssumedTag
  | [] => []
  | s :: rest => solStmtAssumedTags s ++ solStmtListAssumedTags rest

end

end Compiler.Proofs.SolidityImport.SolAST
