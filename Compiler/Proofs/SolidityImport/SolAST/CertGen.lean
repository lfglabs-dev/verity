import Std.Data.HashMap
import Compiler.Proofs.SolidityImport.SolAST.Syntax
import Compiler.Proofs.SolidityImport.SolAST.Eval
import Compiler.Proofs.SolidityImport.SolAST.CertTypes
import Compiler.Proofs.SolidityImport.SolAST.CertChecker

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.CertGen

open Compiler.CompilationModel
  (PackedBits Param ParamType Field FieldType Expr Stmt FunctionSpec CompilationModel)
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST

/-!
# Stage 3 Untrusted Certificate & Trust-Manifest Generator (`CertGen`)

Provides:
1. **Trust-Surface Accounting (`analyzeFunctionTrust`, `analyzeContractTrust`,
   `renderTrustManifestMarkdown`)**:
   Counts total vs proved `SolAST` nodes and produces audit-ready `TRUST_MANIFEST.md`
   tables enumerating every `AssumedTag` with its `AssumedCategory` and `solcNodeId`.
2. **Structural Equivalence Certificate Synthesis (`generateFnCert`, `generateContractCert`)**:
   Walks `prepareModifiedBody` of a `SolFunction` alongside an imported Verity
   `FunctionSpec.body` to synthesize `CertTypes.FnCert` / `CertTypes.ContractCert`
   witnesses for kernel validation in `CertChecker.lean`.
3. **Standalone Lean 4 Certificate Emission (`renderContractCertLean`)**:
   Pretty-prints a `ContractCert` as a clean Lean 4 `def` module for per-contract verification.
-/

/-! ## 1. AST Node Counting & Trust-Manifest Analysis -/

mutual

/-- Count total AST nodes in a `SolExpr` (including subexpressions). -/
def countSolExprNodes : SolExpr → Nat
  | .lit _ _ | .var _ _ | .immutable _ _ | .env _
  | .erc7201Root _ _ | .topSlot _ _ => 1
  | .mapIndex b k _ _ => 1 + countSolExprNodes b + countSolExprNodes k
  | .structFieldSlot b _ _ => 1 + countSolExprNodes b
  | .storageRead s _ _ => 1 + countSolExprNodes s
  | .unOp _ _ _ a => 1 + countSolExprNodes a
  | .binOp _ _ _ l r => 1 + countSolExprNodes l + countSolExprNodes r
  | .cast _ _ a => 1 + countSolExprNodes a
  | .cond c t f => 1 + countSolExprNodes c + countSolExprNodes t + countSolExprNodes f
  | .internalCall _ args _ => 1 + countSolExprListNodes args
  | .assumedExpr _ args _ => 1 + countSolExprListNodes args

def countSolExprListNodes : List SolExpr → Nat
  | [] => 0
  | e :: rest => countSolExprNodes e + countSolExprListNodes rest

end

mutual

/-- Count total AST nodes in a `SolStmt` (including nested blocks and expressions). -/
def countSolStmtNodes : SolStmt → Nat
  | .skip | .placeholder | .declLocal _ _ none => 1
  | .block ss | .uncheckedBlock ss => 1 + countSolStmtListNodes ss
  | .declLocal _ _ (some e) | .assignLocal _ _ e | .assignTuple _ e
  | .reqString e _ | .reqEmpty e | .assertStmt e | .exprStmt e => 1 + countSolExprNodes e
  | .storageWrite s _ _ v => 1 + countSolExprNodes s + countSolExprNodes v
  | .ifStmt c t f =>
      1 + countSolExprNodes c + countSolStmtListNodes t + countSolStmtListNodes f
  | .reqError c _ args => 1 + countSolExprNodes c + countSolExprListNodes args
  | .revertError _ args | .emitEvent _ args | .returnStmts args =>
      1 + countSolExprListNodes args
  | .assumedStmt _ args _ => 1 + countSolExprListNodes args
  | .extCall _ _ t args => 1 + countSolExprNodes t + countSolExprListNodes args

def countSolStmtListNodes : List SolStmt → Nat
  | [] => 0
  | s :: rest => countSolStmtNodes s + countSolStmtListNodes rest

end

/-- Deduplicate `AssumedTag`s while preserving first-seen order. -/
def dedupAssumedTags (tags : List AssumedTag) : List AssumedTag :=
  tags.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []

/-- Analyze a single `SolFunction`'s AST node counts, modifier call argument tags,
    and `solStmtListAssumedTags fn.body` to produce a `TrustManifestEntry`. -/
def analyzeFunctionTrust (fn : SolFunction) : TrustManifestEntry :=
  let modArgNodes :=
    fn.modifiers.foldl (fun acc mc => acc + 1 + countSolExprListNodes mc.args) 0
  let bodyNodes := countSolStmtListNodes fn.body
  let totalNodes := max 1 (modArgNodes + bodyNodes)
  let modTags := fn.modifiers.flatMap fun mc => solExprListAssumedTags mc.args
  let rawTags := modTags ++ solStmtListAssumedTags fn.body
  let tags := dedupAssumedTags rawTags
  let assumedNodeCount := rawTags.length
  let provedNodes := totalNodes - min totalNodes assumedNodeCount
  let status : Compiler.ProofStatus := if tags.isEmpty then .proved else .assumed
  { fnName := fn.name
    status := status
    totalNodes := totalNodes
    provedNodes := provedNodes
    assumedTags := tags }

/-- Contract-aware variant of `analyzeFunctionTrust` that also splices modifier bodies
    from `c.modifiers` via `inlineModifiers`. -/
def analyzeContractFunctionTrust (c : SolContract) (fn : SolFunction) : TrustManifestEntry :=
  match inlineModifiers c fn.modifiers fn.body with
  | some expanded =>
      let totalNodes := max 1 (countSolStmtListNodes expanded)
      let rawTags := solStmtListAssumedTags expanded
      let tags := dedupAssumedTags rawTags
      let provedNodes := totalNodes - min totalNodes rawTags.length
      let status : Compiler.ProofStatus := if tags.isEmpty then .proved else .assumed
      { fnName := fn.name
        status := status
        totalNodes := totalNodes
        provedNodes := provedNodes
        assumedTags := tags }
  | none => analyzeFunctionTrust fn

/-- Compute `TrustManifestEntry` list for every function in `c.functions`. -/
def analyzeContractTrust (c : SolContract) : List TrustManifestEntry :=
  c.functions.map (analyzeContractFunctionTrust c)

/-! ## 2. Markdown Trust-Manifest Renderer (`renderTrustManifestMarkdown`) -/

private def categoryName : AssumedCategory → String
  | .inlineAssembly => "inlineAssembly"
  | .externalCall => "externalCall"
  | .dynamicAbi => "dynamicAbi"
  | .loop => "loop"
  | .unresolvedInternalCall => "unresolvedInternalCall"

private def statusBadge : Compiler.ProofStatus → String
  | .proved => "PROVED"
  | .assumed => "ASSUMED"
  | .unchecked => "UNCHECKED"

/-- Render an audit-ready `TRUST_MANIFEST.md` table for `c` and `entries`. -/
def renderTrustManifestMarkdown (c : SolContract) (entries : List TrustManifestEntry) : String :=
  let totalFns := entries.length
  let provedFns := (entries.filter (·.status == .proved)).length
  let assumedFns := (entries.filter (·.status == .assumed)).length
  let totalNodes := entries.foldl (fun acc e => acc + e.totalNodes) 0
  let provedNodes := entries.foldl (fun acc e => acc + e.provedNodes) 0
  let allTagPairs : List (String × AssumedTag) :=
    entries.flatMap fun e => e.assumedTags.map fun t => (e.fnName, t)
  let headerLines :=
    [ s!"# Trust Manifest — `{c.name}`"
    , ""
    , s!"- **Contract**: `{c.name}`"
    , s!"- **Solidity Compiler**: `solc {c.solcVersion}`"
    , s!"- **Functions Analyzed**: {totalFns} ({provedFns} `PROVED`, {assumedFns} `ASSUMED`)"
    , s!"- **AST Nodes**: {provedNodes} / {totalNodes} core proved ({allTagPairs.length} assumed leaf occurrences)"
    , ""
    , "## Per-Function Verification Status"
    , ""
    , "| Function | Status | Total Nodes | Proved Nodes | Assumed Leaves |"
    , "| :--- | :--- | ---: | ---: | :--- |" ]
  let fnRows :=
    entries.map fun e =>
      let tagSummary :=
        if e.assumedTags.isEmpty then "—"
        else String.intercalate ", " (e.assumedTags.map fun t => s!"`{t.id}` ({categoryName t.category} #{t.solcNodeId})")
      s!"| `{e.fnName}` | `{statusBadge e.status}` | {e.totalNodes} | {e.provedNodes} | {tagSummary} |"
  let leafSection :=
    if allTagPairs.isEmpty then
      [ ""
      , "## Assumed Leaf Registry"
      , ""
      , "None — 100% of analyzed functions lie strictly within the proved `SolAST` fragment."
      , "" ]
    else
      let rows :=
        allTagPairs.map fun (fnNm, t) =>
          s!"| `{fnNm}` | `{t.id}` | `{categoryName t.category}` | `{t.solcNodeId}` | `{statusBadge t.status}` |"
      [ ""
      , "## Assumed Leaf Registry"
      , ""
      , "| Function | Tag ID | Category | `solc` Node ID | Status |"
      , "| :--- | :--- | :--- | ---: | :--- |" ] ++ rows ++ [""]
  String.intercalate "\n" (headerLines ++ fnRows ++ leafSection)

/-! ## 3. Structural Equivalence Certificate Synthesis (`generateFnCert`) -/

/-- Structural equality check on core Verity `Expr` nodes (since `Expr` does not derive `BEq`). -/
def verityExprEq : Expr → Expr → Bool
  | .literal a, .literal b => a == b
  | .param a, .param b => a == b
  | .localVar a, .localVar b => a == b
  | .immutable a, .immutable b => a == b
  | .storage a, .storage b => a == b
  | .storageAddr a, .storageAddr b => a == b
  | .caller, .caller
  | .contractAddress, .contractAddress
  | .txOrigin, .txOrigin
  | .chainid, .chainid
  | .msgValue, .msgValue
  | .selfBalance, .selfBalance
  | .blockTimestamp, .blockTimestamp
  | .blockNumber, .blockNumber
  | .baseFee, .baseFee
  | .gasPrice, .gasPrice => true
  | .storageArrayElement f1 i1, .storageArrayElement f2 i2 =>
      f1 == f2 && verityExprEq i1 i2
  | .mapping f1 k1, .mapping f2 k2 =>
      f1 == f2 && verityExprEq k1 k2
  | .mappingUint f1 k1, .mappingUint f2 k2 =>
      f1 == f2 && verityExprEq k1 k2
  | .keccak256 o1 s1, .keccak256 o2 s2 =>
      verityExprEq o1 o2 && verityExprEq s1 s2
  | .add a1 b1, .add a2 b2
  | .sub a1 b1, .sub a2 b2
  | .mul a1 b1, .mul a2 b2
  | .div a1 b1, .div a2 b2
  | .sdiv a1 b1, .sdiv a2 b2
  | .mod a1 b1, .mod a2 b2
  | .smod a1 b1, .smod a2 b2
  | .bitAnd a1 b1, .bitAnd a2 b2
  | .bitOr a1 b1, .bitOr a2 b2
  | .bitXor a1 b1, .bitXor a2 b2
  | .shl a1 b1, .shl a2 b2
  | .shr a1 b1, .shr a2 b2
  | .sar a1 b1, .sar a2 b2
  | .signextend a1 b1, .signextend a2 b2
  | .eq a1 b1, .eq a2 b2
  | .ge a1 b1, .ge a2 b2
  | .gt a1 b1, .gt a2 b2
  | .sgt a1 b1, .sgt a2 b2
  | .lt a1 b1, .lt a2 b2
  | .slt a1 b1, .slt a2 b2
  | .le a1 b1, .le a2 b2
  | .logicalAnd a1 b1, .logicalAnd a2 b2
  | .logicalOr a1 b1, .logicalOr a2 b2
  | .min a1 b1, .min a2 b2
  | .max a1 b1, .max a2 b2 =>
      verityExprEq a1 a2 && verityExprEq b1 b2
  | .bitNot a1, .bitNot a2
  | .logicalNot a1, .logicalNot a2 =>
      verityExprEq a1 a2
  | .ite c1 t1 f1, .ite c2 t2 f2 =>
      verityExprEq c1 c2 && verityExprEq t1 t2 && verityExprEq f1 f2
  | _, _ => false

/-- Mirror of `StorageLayout.verityCleanExpr` for recognizing cleaned Verity expressions. -/
def expectedVerityCleanExpr : SolType → Expr → Expr
  | .uintN bits, e =>
      if 256 ≤ bits then e else .bitAnd e (.literal (2 ^ bits - 1))
  | .intN bits, e =>
      if 0 < bits && bits < 256 then .signextend (.literal (bits / 8 - 1)) e else e
  | .address, e =>
      .bitAnd e (.literal (2 ^ 160 - 1))
  | .bool, e =>
      .logicalNot (.logicalNot e)
  | .bytesN n, e =>
      .bitAnd e (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))))
  | .enumTy _, e => e
  | .udvt _ u, e => expectedVerityCleanExpr u e
  | .storagePtr _, e => e
  | .opaqueDynamic _, e => e

private def unwrapCleanedExpr? (ty : SolType) (vExpr : Expr) : Option Expr :=
  match ty.base, vExpr with
  | .uintN bits, .bitAnd inner (.literal m) =>
      if bits < 256 && m == 2 ^ bits - 1 then some inner else none
  | .intN bits, .signextend (.literal idx) inner =>
      if 0 < bits && bits < 256 && idx == bits / 8 - 1 then some inner else none
  | .address, .bitAnd inner (.literal m) =>
      if m == 2 ^ 160 - 1 then some inner else none
  | .bool, .logicalNot (.logicalNot inner) =>
      some inner
  | .bytesN n, .bitAnd inner (.literal m) =>
      if 0 < n && n < 32 && m == (2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n)) then some inner else none
  | _, _ => none

private def expectedEnvExpr : SolEnvVar → Expr
  | .msgSender => .caller
  | .msgValue => .msgValue
  | .thisAddress => .contractAddress
  | .txOrigin => .txOrigin
  | .blockTimestamp => .blockTimestamp
  | .blockNumber => .blockNumber
  | .chainId => .chainid
  | .baseFee => .baseFee
  | .gasPrice => .gasPrice
  | .selfBalance => .selfBalance

/-- Match a leading nonpayable `msg.value == 0` guard in `vSpec.body` when `!fn.isPayable`. -/
def stripNonpayableGuard (isPayable : Bool) (vBody : List Stmt) : Bool × List Stmt :=
  if isPayable then
    (false, vBody)
  else
    match vBody with
    | .require (.eq .msgValue (.literal 0)) "" :: rest
    | .require (.eq (.literal 0) .msgValue) "" :: rest
    | .ite (.eq .msgValue (.literal 0)) [] [.revertEmpty] :: rest
    | .ite (.gt .msgValue (.literal 0)) [.revertEmpty] [] :: rest
    | .ite .msgValue [.revertEmpty] [] :: rest =>
        (true, rest)
    | _ => (false, vBody)

structure CertMatchState where
  localMap : Std.HashMap String String := {}
  rawStorageField : String := "_verity_raw_storage"

private def CertMatchState.isMappedVerVar (st : CertMatchState) (vName : String) : Bool :=
  st.localMap.toList.any fun (_, target) => target == vName

/-- All ways to split `xs` into `(prefix, suffix)`. -/
private def allSplits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
      ([], x :: xs) :: (allSplits xs).map fun (l, r) => (x :: l, r)

private def flattenTopBlocks : List SolStmt → List SolStmt
  | [] => []
  | .block inner :: rest => flattenTopBlocks inner ++ flattenTopBlocks rest
  | s :: rest => s :: flattenTopBlocks rest

private def splitFlatAroundPlaceholder : List SolStmt → Option (List SolStmt × List SolStmt)
  | [] => none
  | .placeholder :: rest =>
      if rest.any (· == .placeholder) then none else some ([], rest)
  | s :: rest =>
      match splitFlatAroundPlaceholder rest with
      | some (pre, suf) => some (s :: pre, suf)
      | none => none

/-- Split a modifier's statement list around a single top-level `.placeholder`. -/
def splitAroundPlaceholder (stmts : List SolStmt) : Option (List SolStmt × List SolStmt) :=
  splitFlatAroundPlaceholder (flattenTopBlocks stmts)

/-- Extract the underlying scalar/operand expressions from a pure Verity binary expression
    (peeling outer cleanup masks when present). -/
private def matchVerityPureBin? (op : SolBinOp) (ty : SolType) (vExpr : Expr) :
    Option (Expr × Expr) :=
  let core := (unwrapCleanedExpr? ty vExpr).getD vExpr
  match op, core with
  | .add, .add a b => some (a, b)
  | .sub, .sub a b => some (a, b)
  | .mul, .mul a b => some (a, b)
  | .div, .div a b | .div, .sdiv a b => some (a, b)
  | .mod, .mod a b | .mod, .smod a b => some (a, b)
  | .exp, .externalCall fn [a, b] =>
      if fn == Compiler.CompilationModel.builtinExpName then some (a, b) else none
  | .bitAnd, .bitAnd a b => some (a, b)
  | .bitOr, .bitOr a b => some (a, b)
  | .bitXor, .bitXor a b => some (a, b)
  | .shl, .shl s v => some (v, s)
  | .shr, .shr s v | .shr, .sar s v => some (v, s)
  | .eq, .eq a b => some (a, b)
  | .neq, .logicalNot (.eq a b) => some (a, b)
  | .lt, .lt a b | .lt, .slt a b => some (a, b)
  | .le, .le a b | .le, .logicalNot (.sgt a b) | .le, .logicalNot (.gt a b) => some (a, b)
  | .gt, .gt a b | .gt, .sgt a b => some (a, b)
  | .ge, .ge a b | .ge, .logicalNot (.slt a b) | .ge, .logicalNot (.lt a b) => some (a, b)
  | .logAnd, .logicalAnd a b => some (a, b)
  | .logOr, .logicalOr a b => some (a, b)
  | _, _ => none

private def matchVerityPureUn? (op : SolUnOp) (ty : SolType) (vExpr : Expr) : Option Expr :=
  let core := (unwrapCleanedExpr? ty vExpr).getD vExpr
  match op, core with
  | .neg, .sub (.literal 0) a => some a
  | .bitNot, .bitNot a => some a
  | .logNot, .logicalNot a => some a
  | _, _ => none

/-- Extract operands `(vA, vB)` from the condition/branches of a checked-arithmetic `Stmt.ite`. -/
private def extractCheckedArithOperands? (op : SolBinOp) (iteStmt : Stmt)
    (auxRhs? : Option Expr) : Option (Expr × Expr) :=
  match auxRhs? with
  | some (.add a b) | some (.sub a b) | some (.mul a b) => some (a, b)
  | _ =>
      match op, iteStmt with
      | .add, .ite (.lt (.add a b) _) _ _ => some (a, b)
      | .add, .ite (.lt (.literal _) (.add a b)) _ _ => some (a, b)
      | .add, .ite _ _ [.assignVar _ (.add a b)] => some (a, b)
      | .sub, .ite (.lt a b) _ _ => some (a, b)
      | .sub, .ite _ _ [.assignVar _ (.sub a b)] => some (a, b)
      | .mul, .ite (.eq a (.literal 0)) [.assignVar _ (.mul _ b)] _ => some (a, b)
      | .div, .ite (.eq b (.literal 0)) _ [.assignVar _ (.div a _)] => some (a, b)
      | .div, .ite (.eq b (.literal 0)) _ [.ite _ _ [.assignVar _ (.sdiv a _)]] => some (a, b)
      | .mod, .ite (.eq b (.literal 0)) _ [.assignVar _ (.mod a _)] => some (a, b)
      | .mod, .ite (.eq b (.literal 0)) _ [.assignVar _ (.smod a _)] => some (a, b)
      | .exp, .ite _ _ [.assignVar _ (.externalCall _ [a, b])] => some (a, b)
      | _, _ => none

/-- The SolAST type of an expression's result word, when it is syntactic. -/
def solExprResultTy? : SolExpr → Option SolType
  | .lit _ ty | .var _ ty | .immutable _ ty | .storageRead _ _ ty | .cast _ ty _ => some ty
  | .unOp .logNot _ _ _ => some .bool
  | .unOp _ ty _ _ => some ty
  | .binOp op ty _ _ _ =>
      match op with
      | .eq | .neq | .lt | .le | .gt | .ge | .logAnd | .logOr => some .bool
      | _ => some ty
  | _ => none

mutual

/-- Match a `SolExpr` against a Verity `(vPre, vExpr)` slice, returning `Option ExprCert`. -/
def matchExprSlice (fuel : Nat) (c : SolContract) (st : CertMatchState)
    (sExpr : SolExpr) (vPre : List Stmt) (vExpr : Expr) : Option ExprCert :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let direct? : Option ExprCert :=
        match sExpr with
        | .lit val ty =>
            if vPre.isEmpty then
              match vExpr with
              | .literal n =>
                  if n == (ty.clean val).val || n == val.val then some .lit else none
              | _ => none
            else none

        | .var name ty =>
            if vPre.isEmpty then
              let expectedVer := st.localMap[name]?.getD name
              match unwrapCleanedExpr? ty vExpr with
              | some (.localVar vn) | some (.param vn) =>
                  if vn == expectedVer then some (.var vn true) else none
              | _ =>
                  match vExpr with
                  | .localVar vn | .param vn =>
                      if vn == expectedVer then some (.var vn false) else none
                  | _ => none
            else none

        | .immutable name ty =>
            if vPre.isEmpty then
              match unwrapCleanedExpr? ty vExpr with
              | some (.immutable inm) =>
                  if inm == name then some (.immutable true) else none
              | _ =>
                  match vExpr with
                  | .immutable inm =>
                      if inm == name then some (.immutable false) else none
                  | _ => none
            else none

        | .env v =>
            if vPre.isEmpty && verityExprEq vExpr (expectedEnvExpr v) then some .env
            else none

        | .erc7201Root slotConst _ =>
            if vPre.isEmpty then
              match vExpr with
              | .literal n => if n == slotConst.val then some .erc7201Root else none
              | _ => none
            else none

        | .topSlot slotConst _ =>
            if vPre.isEmpty then
              match vExpr with
              | .literal n => if n == slotConst.val then some .topSlot else none
              | _ => none
            else none

        | .structFieldSlot base off _ =>
            if off == 0 then
              match vExpr with
              | .add vBase (.literal 0) =>
                  (matchExprSlice fuel' c st base vPre vBase).map
                    (fun bc => .structFieldSlot bc true)
              | _ =>
                  (matchExprSlice fuel' c st base vPre vExpr).map
                    (fun bc => .structFieldSlot bc false)
            else
              match vExpr with
              | .add vBase (.literal n) =>
                  if n == off then
                    (matchExprSlice fuel' c st base vPre vBase).map
                      (fun bc => .structFieldSlot bc false)
                  else none
              | _ => none

        | .mapIndex base key _ _ =>
            match vExpr with
            | .localVar slotTmp =>
                if vPre.length ≥ 3 then
                  let prefixPre := vPre.take (vPre.length - 3)
                  let tail3 := vPre.drop (vPre.length - 3)
                  match tail3 with
                  | [ .mstore (.literal 0) vKey,
                      .mstore (.literal 32) vBase,
                      .letVar sTmp (.keccak256 (.literal 0) (.literal 64)) ] =>
                      if sTmp != slotTmp then none
                      else
                        -- Try uncaptured `prefixPre = basePre ++ keyPre` first, then captured base
                        let uncaptured? :=
                          (allSplits prefixPre).findSome? fun (bPre, kPre) => do
                            let bCert ← matchExprSlice fuel' c st base bPre vBase
                            let kCert ← matchExprSlice fuel' c st key kPre vKey
                            pure (ExprCert.mapIndex bCert kCert slotTmp none)
                        match uncaptured? with
                        | some cert => some cert
                        | none =>
                            match vBase with
                            | .localVar capTmp =>
                                (allSplits prefixPre).findSome? fun (bPre, capAndKey) =>
                                  match capAndKey with
                                  | .letVar cTmp vBaseRaw :: kPre =>
                                      if cTmp != capTmp then none
                                      else do
                                        let bCert ← matchExprSlice fuel' c st base bPre vBaseRaw
                                        let kCert ← matchExprSlice fuel' c st key kPre vKey
                                        pure (ExprCert.mapIndex bCert kCert slotTmp (some capTmp))
                                  | _ => none
                            | _ => none
                  | _ => none
                else none
            | _ => none

        | .storageRead slotExpr none ty =>
            match vPre, vExpr with
            | [], .storage f | [], .storageAddr f =>
                some (.directStorageRead f)
            | _, _ =>
                match unwrapCleanedExpr? ty vExpr with
                | some (.storageArrayElement rf vSlot) =>
                    if rf == st.rawStorageField then
                      (matchExprSlice fuel' c st slotExpr vPre vSlot).map
                        (fun sc => .storageReadUnpacked sc true)
                    else none
                | _ =>
                    match vExpr with
                    | .storageArrayElement rf vSlot =>
                        if rf == st.rawStorageField then
                          (matchExprSlice fuel' c st slotExpr vPre vSlot).map
                            (fun sc => .storageReadUnpacked sc false)
                        else none
                    | _ => none

        | .storageRead slotExpr (some pb) _ =>
            match vPre, vExpr with
            | [], .storage f | [], .storageAddr f =>
                some (.directStorageRead f)
            | _, _ =>
                -- Extract underlying `.storageArrayElement rawField vSlot` inside packed shift/mask
                let rec extractRawSlot (e : Expr) : Option (Expr × Bool) :=
                  match e with
                  | .bitAnd (.shr (.literal off) (.storageArrayElement rf vSlot)) (.literal _) =>
                      if rf == st.rawStorageField && off == pb.offset then some (vSlot, false)
                      else none
                  | .bitAnd (.storageArrayElement rf vSlot) (.literal _) =>
                      if rf == st.rawStorageField && pb.offset == 0 then some (vSlot, true)
                      else none
                  | .signextend _ inner
                  | .logicalNot inner => extractRawSlot inner
                  | .eq inner (.literal 0) => extractRawSlot inner
                  | _ => none
                match extractRawSlot vExpr with
                | some (vSlot, offZero) =>
                    (matchExprSlice fuel' c st slotExpr vPre vSlot).map
                      (fun sc => .storageReadPacked sc offZero)
                | none => none

        | .unOp op ty checked arg =>
            match matchVerityPureUn? op ty vExpr with
            | some vArg =>
                let argCore := (unwrapCleanedExpr? ty vArg).getD vArg
                match matchExprSlice fuel' c st arg vPre vArg with
                | some ac => some (.unOpPure ac)
                | none => (matchExprSlice fuel' c st arg vPre argCore).map .unOpPure
            | none =>
                if op == .neg && checked then
                  match vExpr, vPre.reverse with
                  | .localVar destTmp, .ite (.eq vArg _) _ _ :: revRest =>
                      let argPre :=
                        match revRest with
                        | .letVar dTmp (.literal 0) :: rest2 =>
                            if dTmp == destTmp then rest2.reverse else revRest.reverse
                        | _ => revRest.reverse
                      let argCore := (unwrapCleanedExpr? ty vArg).getD vArg
                      match matchExprSlice fuel' c st arg argPre vArg with
                      | some ac => some (.unOpCheckedNeg ac destTmp)
                      | none =>
                          (matchExprSlice fuel' c st arg argPre argCore).map
                            (fun ac => .unOpCheckedNeg ac destTmp)
                  | _, _ => none
                else none

        | .binOp op ty checked lhs rhs =>
            if op == .logAnd || op == .logOr then
              match vExpr, vPre.reverse with
              | .localVar destTmp, .ite vCond tBr eBr :: revRest =>
                  let (lhsPre, hasInit) :=
                    match revRest with
                    | .letVar dTmp (.literal _) :: rest2 =>
                        if dTmp == destTmp then (rest2.reverse, true) else (revRest.reverse, false)
                    | _ => (revRest.reverse, false)
                  let _ := hasInit
                  let vLhs :=
                    match vCond with
                    | .logicalNot (.eq inner (.literal 0)) => inner
                    | _ => vCond
                  let branchBody := if op == .logAnd then tBr else eBr
                  match branchBody.reverse with
                  | .assignVar dTmp vRhsRaw :: revRhsPre =>
                      if dTmp != destTmp then none
                      else
                        let vRhs :=
                          match vRhsRaw with
                          | .logicalNot (.eq inner (.literal 0)) => inner
                          | _ => vRhsRaw
                        do
                          let lc ← matchExprSlice fuel' c st lhs lhsPre vLhs
                          let rc ← matchExprSlice fuel' c st rhs revRhsPre.reverse vRhs
                          pure (.binOpShortCircuit lc rc destTmp)
                  | _ => none
              | _, _ =>
                  match matchVerityPureBin? op ty vExpr with
                  | some (vL, vR) =>
                      (allSplits vPre).findSome? fun (lPre, rPre) => do
                        let lc ← matchExprSlice fuel' c st lhs lPre vL
                        let rc ← matchExprSlice fuel' c st rhs rPre vR
                        pure (.binOpPure lc rc)
                  | none => none
            else
              -- Try pure binary op first, then checked-arithmetic `ite` pattern
              let pureTry? : Option ExprCert :=
                match matchVerityPureBin? op ty vExpr with
                | some (vL, vR) =>
                    let vLCore := (unwrapCleanedExpr? ty vL).getD vL
                    let vRCore := (unwrapCleanedExpr? ty vR).getD vR
                    (allSplits vPre).findSome? fun (lPre, rPre) => do
                      let lc ← (matchExprSlice fuel' c st lhs lPre vL).orElse
                        (fun _ => matchExprSlice fuel' c st lhs lPre vLCore)
                      let rc ← (matchExprSlice fuel' c st rhs rPre vR).orElse
                        (fun _ => matchExprSlice fuel' c st rhs rPre vRCore)
                      pure (.binOpPure lc rc)
                | none => none
              match pureTry? with
              | some cert => some cert
              | none =>
                  if !checked then none
                  else
                    match vExpr, vPre.reverse with
                    | .localVar destTmp, iteStmt@(.ite _ _ _) :: revBeforeIte =>
                        let (revOperands, auxOpt, auxRhsOpt) :=
                          match revBeforeIte with
                          | .letVar dTmp (.literal 0) :: .letVar auxTmp auxRhs :: rest =>
                              let isAux : Bool :=
                                match auxRhs with
                                | .add _ _ | .sub _ _ | .mul _ _ => true
                                | _ => false
                              if dTmp == destTmp && isAux then (rest, some auxTmp, some auxRhs)
                              else if dTmp == destTmp then
                                (.letVar auxTmp auxRhs :: rest, none, none)
                              else (revBeforeIte, none, none)
                          | .letVar dTmp (.literal 0) :: rest =>
                              if dTmp == destTmp then (rest, none, none)
                              else (revBeforeIte, none, none)
                          | _ => (revBeforeIte, none, none)
                        match extractCheckedArithOperands? op iteStmt auxRhsOpt with
                        | some (vA, vB) =>
                            let vACore := (unwrapCleanedExpr? ty vA).getD vA
                            let vBCore := (unwrapCleanedExpr? ty vB).getD vB
                            (allSplits revOperands.reverse).findSome? fun (lPre, rPre) => do
                              let lc ← (matchExprSlice fuel' c st lhs lPre vA).orElse
                                (fun _ => matchExprSlice fuel' c st lhs lPre vACore)
                              let rc ← (matchExprSlice fuel' c st rhs rPre vB).orElse
                                (fun _ => matchExprSlice fuel' c st rhs rPre vBCore)
                              pure (.binOpCheckedArith lc rc destTmp auxOpt)
                        | none => none
                    | _, _ => none

        | .cast fromTy toTy arg =>
            match toTy.base with
            | .enumTy _ =>
                match vExpr, vPre.reverse with
                | .localVar destTmp, .ite (.lt (.literal _) vArg) _ [.assignVar dTmp _] :: revRest =>
                    if dTmp != destTmp then none
                    else
                      let argPre :=
                        match revRest with
                        | .letVar d2 (.literal 0) :: rest2 =>
                            if d2 == destTmp then rest2.reverse else revRest.reverse
                        | _ => revRest.reverse
                      (matchExprSlice fuel' c st arg argPre vArg).map
                        (fun ac => .castEnum ac (some destTmp))
                | _, .ite (.lt (.literal _) vArg) _ [] :: revRest =>
                    (matchExprSlice fuel' c st arg revRest.reverse vArg).map
                      (fun ac => .castEnum ac none)
                | _, _ =>
                    (matchExprSlice fuel' c st arg vPre vExpr).map .castScalar
            | _ =>
                -- Unwrap alignment shifts (`shr` / `shl`) and scalar cleanups on `vExpr`
                let candidates : List Expr :=
                  let u1 := (unwrapCleanedExpr? toTy vExpr).getD vExpr
                  let u2 :=
                    match u1 with
                    | .shr (.literal _) inner | .shl (.literal _) inner => inner
                    | _ => u1
                  let u3 := (unwrapCleanedExpr? fromTy u2).getD u2
                  [vExpr, u1, u2, u3]
                candidates.findSome? fun cand =>
                  (matchExprSlice fuel' c st arg vPre cand).map .castScalar

        | .cond cE tE fE =>
            match vExpr with
            | .ite vC vT vF =>
                do
                  let cc ← matchExprSlice fuel' c st cE vPre vC
                  let tc ← matchExprSlice fuel' c st tE [] vT
                  let fc ← matchExprSlice fuel' c st fE [] vF
                  pure (.condPure cc tc fc)
            | .localVar destTmp =>
                match vPre.reverse with
                | .ite vC tBr fBr :: revRest =>
                    let condPre :=
                      match revRest with
                      | .letVar dTmp (.literal 0) :: rest2 =>
                          if dTmp == destTmp then rest2.reverse else revRest.reverse
                      | _ => revRest.reverse
                    match tBr.reverse, fBr.reverse with
                    | .assignVar dt1 vT :: revTPre, .assignVar dt2 vF :: revFPre =>
                        if dt1 != destTmp || dt2 != destTmp then none
                        else do
                          let cc ← matchExprSlice fuel' c st cE condPre vC
                          let tc ← matchExprSlice fuel' c st tE revTPre.reverse vT
                          let fc ← matchExprSlice fuel' c st fE revFPre.reverse vF
                          pure (.condBranch cc tc fc destTmp)
                    | _, _ => none
                | _ => none
            | _ => none

        | .internalCall callee args _ =>
            do
              let calleeFn ← c.findFn? callee
              let pCount := calleeFn.params.length
              let rCount := calleeFn.returns.length
              guard (rCount == 1)
              let retVer ←
                match vExpr with
                | .localVar rv => some rv
                | _ => none
              let (outerStmts, innerBody?) ← prepareModifiedBody c calleeFn.modifiers calleeFn.body
              -- Search split `vPre = argsPre ++ retAndParamDecls ++ calleeVBody`
              (allSplits vPre).findSome? fun (argsAndDecls, calleeVBody) =>
                if argsAndDecls.length < pCount + rCount then none
                else
                  let argsPre := argsAndDecls.take (argsAndDecls.length - (pCount + rCount))
                  let declSlice := argsAndDecls.drop (argsAndDecls.length - (pCount + rCount))
                  -- Support both `(paramLets ++ retLets)` and `(retLets ++ paramLets)` orderings
                  let tryLayout (pLets rLets : List Stmt) : Option ExprCert := do
                    let rNames ← rLets.mapM fun
                      | .letVar rn (.literal 0) => some rn
                      | _ => none
                    guard (rNames == [retVer])
                    let pPairs ← pLets.mapM fun
                      | .letVar pn pExpr => some (pn, pExpr)
                      | _ => none
                    let pNames := pPairs.map (·.1)
                    let pExprs := pPairs.map (·.2)
                    let argCerts ← matchExprListSlices fuel' c st args argsPre pExprs
                    let calleeLocalMap :=
                      ((calleeFn.params.zip pNames).foldl
                        (fun m (sp, vn) => if sp.name.isEmpty then m else m.insert sp.name vn)
                        ({} : Std.HashMap String String))
                      |> fun m0 =>
                          (calleeFn.returns.zip rNames).foldl
                            (fun m (sr, vn) => if sr.name.isEmpty then m else m.insert sr.name vn)
                            m0
                    let calleeSt : CertMatchState :=
                      { localMap := calleeLocalMap, rawStorageField := st.rawStorageField }
                    let (bodyCert, _) ←
                      matchModifiedStmts fuel' c calleeSt outerStmts innerBody? calleeVBody
                    pure (.internalCall argCerts pNames rNames bodyCert)
                  (tryLayout (declSlice.take pCount) (declSlice.drop pCount)).orElse fun _ =>
                    tryLayout (declSlice.drop rCount) (declSlice.take rCount)

        | .assumedExpr tag args _ =>
            let trivArgCerts := ExprCertList.ofList (args.map fun _ => ExprCert.lit)
            let matchedArgs? :=
              match args with
              | [] => some (ExprCertList.nil, vPre)
              | _ =>
                  -- Package remaining statements + target expression under explicit `AssumedTag`
                  some (trivArgCerts, vPre)
            match matchedArgs? with
            | some (ac, remPre) => some (.assumedExpr tag ac remPre [vExpr])
            | none => none
      -- A call the model inlined: certify the SolAST-side inlining instead.
      let inlined? : Option ExprCert :=
        match sExpr with
        | .internalCall f args retTys => do
            let fn ← c.findFn? f
            let σ ← Inline.paramSubstOf fn.params args
            let e' ← Inline.inlineCallee fn σ
            guard (Inline.inlineCallOk fn retTys)
            guard ((Inline.calleeResultExprs fn).all fun x =>
              retTys.all fun rt => CertChecker.solExprAlwaysCleanFor rt x)
            let inner ← matchExprSlice fuel' c st e' vPre vExpr
            pure (.inlinedCall inner)
        | _ => none
      -- The model cleans again a value that is already clean at its type.
      let recleaned? : Option ExprCert :=
        match solExprResultTy? sExpr with
        | some ty =>
            let cands : List Expr :=
              match vExpr with
              | .bitAnd v _ | .signextend _ v => [v]
              | .logicalNot (.logicalNot v) => [v]
              | _ => []
            cands.findSome? fun v =>
              if CertChecker.exprEq vExpr (Proofs.NarrowArith.cleanVerityExpr ty v) &&
                  CertChecker.solExprAlwaysCleanFor ty sExpr then
                (matchExprSlice fuel' c st sExpr vPre v).map (.cleaned ty)
              else none
        | none => none
      match (inlined?.orElse fun _ => direct?).orElse fun _ => recleaned? with
      | some cert => some cert
      | none =>
          -- Fallback: the operand is an unmapped temporary bound by the last statement of
          -- the prelude (`let t := e; … t …`, the importer's let-normal form).
          let trailing? : Option ExprCert :=
            match vExpr with
            | .localVar t =>
                if st.isMappedVerVar t then none
                else
                  match vPre.reverse with
                  | .letVar t' rhs :: revRest =>
                      if t' == t then
                        (matchExprSlice fuel' c st sExpr revRest.reverse rhs).map
                          (.withDeadTempLet t rhs)
                      else none
                  | _ => none
            | _ => none
          match trailing? with
          | some cert => some cert
          | none =>
              -- Fallback: absorb leading unmapped dead compiler temporary `Stmt.letVar`
              match vPre with
              | .letVar tmpName rhs :: restPre =>
                  if !st.isMappedVerVar tmpName then
                    (matchExprSlice fuel' c st sExpr restPre vExpr).map
                      (.withDeadTempLet tmpName rhs)
                  else none
              | _ => none

/-- Match a list of `SolExpr`s against `vPre` and `vExprs` left-to-right. -/
def matchExprListSlices (fuel : Nat) (c : SolContract) (st : CertMatchState)
    (sExprs : List SolExpr) (vPre : List Stmt) (vExprs : List Expr) : Option ExprCertList :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match sExprs, vExprs with
      | [], [] => if vPre.isEmpty then some .nil else none
      | [e], [ve] =>
          (matchExprSlice fuel' c st e vPre ve).map (fun hd => .cons hd .nil)
      | e :: es, ve :: ves =>
          (allSplits vPre).findSome? fun (pre1, preRest) => do
            let hd ← matchExprSlice fuel' c st e pre1 ve
            let tl ← matchExprListSlices fuel' c st es preRest ves
            pure (.cons hd tl)
      | _, _ => none

/-- Match a single `SolStmt` against an exact Verity statement slice `vSlice`. -/
def matchSingleStmt (fuel : Nat) (c : SolContract) (st : CertMatchState)
    (s : SolStmt) (vSlice : List Stmt) : Option (StmtCert × CertMatchState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let direct? : Option (StmtCert × CertMatchState) :=
        match s with
        | .skip =>
            if vSlice.isEmpty then some (.skip, st) else none

        | .block inner =>
            (matchStmtList fuel' c st inner vSlice).map fun (ic, _) => (.block ic, st)

        | .uncheckedBlock inner =>
            (matchStmtList fuel' c st inner vSlice).map fun (ic, _) => (.uncheckedBlock ic, st)

        | .declLocal name _ none =>
            match vSlice with
            | [.letVar verName (.literal 0)] =>
                let st' := { st with localMap := st.localMap.insert name verName }
                some (.declLocalNone verName, st')
            | _ => none

        | .declLocal name _ (some initExpr) =>
            match vSlice.reverse with
            | .letVar verName vInit :: revPre =>
                (matchExprSlice fuel' c st initExpr revPre.reverse vInit).map fun ic =>
                  let st' := { st with localMap := st.localMap.insert name verName }
                  (.declLocalSome verName ic, st')
            | _ => none

        | .assignLocal name _ rhs =>
            match vSlice.reverse with
            | .assignVar verName vRhs :: revPre =>
                let expectedVer := st.localMap[name]?.getD name
                if verName != expectedVer then none
                else
                  (matchExprSlice fuel' c st rhs revPre.reverse vRhs).map fun rc =>
                    (.assignLocal verName rc, st)
            | _ => none

        | .assignTuple names rhs =>
            match rhs with
            | .assumedExpr tag args _ =>
                let outPairs : List (Option String × Option Expr) :=
                  names.map fun nOpt => (nOpt, none)
                let _ := outPairs
                let verNames : List (Option String) :=
                  names.map fun
                    | none => none
                    | some nm => some (st.localMap[nm]?.getD nm)
                let vExprs := verNames.map fun
                  | none => Expr.literal 0
                  | some vn => Expr.localVar vn
                let trivArgs := ExprCertList.ofList (args.map fun _ => ExprCert.lit)
                some (.assignTuple verNames (.assumedExpr tag trivArgs vSlice vExprs), st)
            | _ =>
                let nonNoneCount := (names.filter Option.isSome).length
                if vSlice.length < nonNoneCount then none
                else
                  let prePart := vSlice.take (vSlice.length - nonNoneCount)
                  let asgnPart := vSlice.drop (vSlice.length - nonNoneCount)
                  -- Reconstruct `(verNames, rhsExprs)` aligned with `names`
                  let rec alignAssigns : List (Option String) → List Stmt →
                      Option (List (Option String) × List Expr)
                    | [], [] => some ([], [])
                    | none :: ns, rem => do
                        let (vns, ves) ← alignAssigns ns rem
                        pure (none :: vns, .literal 0 :: ves)
                    | some sName :: ns, .assignVar vName vRhs :: rem => do
                        let expected := st.localMap[sName]?.getD sName
                        guard (vName == expected)
                        let (vns, ves) ← alignAssigns ns rem
                        pure (some vName :: vns, vRhs :: ves)
                    | _, _ => none
                  match alignAssigns names asgnPart with
                  | some (verNames, vExprs) =>
                      match vExprs with
                      | [singleExpr] =>
                          (matchExprSlice fuel' c st rhs prePart singleExpr).map fun rc =>
                            (.assignTuple verNames rc, st)
                      | _ => none
                  | none => none

        | .storageWrite slotExpr none _ rhs =>
            match vSlice.reverse with
            | .setStorageArrayElement rf vSlot vVal :: revPre =>
                if rf != st.rawStorageField then none
                else
                  -- value first (solc order), then the slot
                  (allSplits revPre.reverse).reverse.findSome? fun (vPre, sPre) => do
                    let sc ← matchExprSlice fuel' c st slotExpr sPre vSlot
                    let vc ← matchExprSlice fuel' c st rhs vPre vVal
                    pure (StmtCert.storageWriteUnpacked sc vc, st)
            | _ => none

        | .storageWrite slotExpr (some pb) ty rhs =>
            let extractVal? (curTmp : String) (vSpliced : Expr) : Option (Expr × Bool) :=
              match vSpliced with
              | .bitOr (.bitAnd (.localVar cTmp) _) (.shl (.literal off) (.bitAnd vVal _)) =>
                  if cTmp == curTmp && off == pb.offset then some (vVal, false) else none
              | .bitOr (.bitAnd (.localVar cTmp) _) (.shl (.literal off) vVal) =>
                  if cTmp == curTmp && off == pb.offset then some (vVal, false) else none
              | .bitOr (.bitAnd (.localVar cTmp) _) (.bitAnd vVal _) =>
                  if cTmp == curTmp && pb.offset == 0 then some (vVal, true) else none
              | .bitOr (.bitAnd (.localVar cTmp) _) vVal =>
                  if cTmp == curTmp && pb.offset == 0 then some (vVal, true) else none
              | .bitAnd (.localVar cTmp) _ =>
                  if cTmp == curTmp then some (.literal 0, pb.offset == 0) else none
              | _ => none
            -- value first (solc order), then the slot
            let alignSplit (slotTmp curTmp : String) (vSlot vSpliced : Expr) (pre : List Stmt) :
                Option (StmtCert × CertMatchState) :=
              match extractVal? curTmp vSpliced with
              | some (vVal, offZero) =>
                  let vValCore := (unwrapCleanedExpr? ty vVal).getD vVal
                  -- longest value prelude first: the slot prelude is what follows it
                  (allSplits pre).reverse.findSome? fun (valPre, sPre) => do
                    let sc ← matchExprSlice fuel' c st slotExpr sPre vSlot
                    let vc ← (matchExprSlice fuel' c st rhs valPre vVal).orElse
                      (fun _ => matchExprSlice fuel' c st rhs valPre vValCore)
                    pure (StmtCert.storageWritePacked sc vc slotTmp curTmp offZero, st)
              | none => none
            match vSlice.reverse with
            | .setStorageArrayElement rf (.localVar slotTmp) vSpliced ::
              .letVar curTmp (.storageArrayElement rf2 (.localVar slotTmp2)) ::
              .letVar slotTmp3 vSlot :: revPre =>
                if rf != st.rawStorageField || rf2 != st.rawStorageField ||
                    slotTmp != slotTmp2 || slotTmp != slotTmp3 then none
                else
                  (alignSplit slotTmp curTmp vSlot vSpliced revPre.reverse).orElse fun _ =>
                    -- the slot temporary may belong to the slot prelude: 2-statement tail
                    alignSplit "" curTmp (.localVar slotTmp) vSpliced
                      (revPre.reverse ++ [.letVar slotTmp3 vSlot])
            | .setStorageArrayElement rf vSlot vSpliced ::
              .letVar curTmp (.storageArrayElement rf2 vSlot2) :: revPre =>
                if rf != st.rawStorageField || rf2 != st.rawStorageField || !(CertChecker.exprEq vSlot vSlot2) then none
                else alignSplit "" curTmp vSlot vSpliced revPre.reverse
            | _ => none

        | .ifStmt cond thenBr elseBr =>
            match vSlice.reverse with
            | .ite vCond vThen vElse :: revPre =>
                do
                  let cc ← matchExprSlice fuel' c st cond revPre.reverse vCond
                  let (tc, _) ← matchStmtList fuel' c st thenBr vThen
                  let (ec, _) ← matchStmtList fuel' c st elseBr vElse
                  pure (.ifStmt cc tc ec, st)
            | _ => none

        | .reqEmpty cond =>
            match cond, vSlice with
            | .lit w .bool, [.revertEmpty] =>
                if w.val == 0 then some (.revertEmpty, st) else none
            | _, _ =>
              match vSlice.reverse with
              | .ite vCond [] [.revertEmpty] :: revPre =>
                  (matchExprSlice fuel' c st cond revPre.reverse vCond).map fun cc =>
                    (.reqEmptyIte cc, st)
              | _ => none

        | .reqString cond msg =>
            match vSlice.reverse with
            | .require vCond vMsg :: revPre =>
                if vMsg != msg then none
                else
                  (matchExprSlice fuel' c st cond revPre.reverse vCond).map fun cc =>
                    (.reqString cc, st)
            | _ => none

        | .reqError cond errName args =>
            -- `solc` evaluates the error arguments eagerly and Verity lazily, so the
            -- arguments must match with an empty Verity prelude (see the checker).
            match vSlice.reverse with
            | .requireError vCond vErr vArgs :: revPre =>
                if vErr != errName then none
                else do
                  let cc ← matchExprSlice fuel' c st cond revPre.reverse vCond
                  let acs ← matchExprListSlices fuel' c st args [] vArgs
                  pure (.reqErrorDirect cc acs, st)
            | .ite vCond [] [.revertError vErr vArgs] :: revPre =>
                if vErr != errName then none
                else do
                  let cc ← matchExprSlice fuel' c st cond revPre.reverse vCond
                  let acs ← matchExprListSlices fuel' c st args [] vArgs
                  pure (.reqErrorIte cc acs, st)
            | _ => none

        | .revertError errName args =>
            match vSlice.reverse with
            | .revertError vErr vArgs :: revPre =>
                if vErr != errName then none
                else
                  (matchExprListSlices fuel' c st args revPre.reverse vArgs).map fun acs =>
                    (.revertError acs, st)
            | _ => none

        | .assertStmt cond =>
            match vSlice.reverse with
            | .ite vCond [] [.panicCode (.literal 0x01)] :: revPre
            | .ite vCond [] [.panic _] :: revPre =>
                (matchExprSlice fuel' c st cond revPre.reverse vCond).map fun cc =>
                  (.assertStmt cc, st)
            | _ => none

        | .emitEvent evName args =>
            match vSlice.reverse with
            | .emit vEv vArgs :: revPre =>
                if vEv != evName then none
                else
                  (matchExprListSlices fuel' c st args revPre.reverse vArgs).map fun acs =>
                    (.emitEvent acs, st)
            | _ => none

        | .exprStmt e =>
            (matchExprSlice fuel' c st e vSlice (.literal 0)).map (fun ec => (.exprStmt ec, st))

        | .returnStmts [] =>
            match vSlice with
            | [.stop] => some (.returnEmptyStop, st)
            | [.returnValues []] => some (.returnEmptyValues, st)
            | _ => none

        | .returnStmts [e] =>
            match vSlice.reverse with
            | .return vRet :: revPre =>
                (matchExprSlice fuel' c st e revPre.reverse vRet).map fun vc =>
                  (.returnSingle vc, st)
            | .returnValues [vRet] :: revPre =>
                (matchExprSlice fuel' c st e revPre.reverse vRet).map fun vc =>
                  (.returnSingleValues vc, st)
            | _ => none

        | .returnStmts es =>
            match vSlice.reverse with
            | .returnValues vRets :: revPre =>
                (matchExprListSlices fuel' c st es revPre.reverse vRets).map fun vcs =>
                  (.returnMultiValues vcs, st)
            | _ => none

        | .placeholder => none

        | .assumedStmt tag args outLocals =>
            let trivArgs := ExprCertList.ofList (args.map fun _ => ExprCert.lit)
            let outMap := outLocals.map fun nm => (nm, st.localMap[nm]?.getD nm)
            some (.assumedStmt tag trivArgs outMap vSlice, st)

        | .extCall .. => none

      -- A void call the model inlined: certify the callee's inlined statements.
      let voidInlined? : Option (StmtCert × CertMatchState) :=
        match s with
        | .exprStmt (.internalCall f args []) => do
            let fn ← c.findFn? f
            guard (Inline.inlineVoidOk fn)
            let σ ← Inline.paramSubstOf fn.params args
            let body' ← Inline.substStmts σ fn.body
            let (bc, _) ← matchStmtList fuel' c st body' vSlice
            pure (StmtCert.inlinedVoidCall bc, st)
        | _ => none
      -- A top-level field the model writes by name (`setStorage field v`).
      let named? : Option (StmtCert × CertMatchState) :=
        match s, vSlice.reverse with
        | .storageWrite (.topSlot _ _) _ ty rhs, .setStorage f vVal :: revPre =>
            let vValCore := (unwrapCleanedExpr? ty vVal).getD vVal
            ((matchExprSlice fuel' c st rhs revPre.reverse vVal).orElse
              (fun _ => matchExprSlice fuel' c st rhs revPre.reverse vValCore)).map
              fun vc => (StmtCert.directStorageWrite f vc, st)
        | _, _ => none
      match (voidInlined?.orElse fun _ => named?).orElse (fun _ => direct?) with
      | some res => some res
      | none =>
          -- Fallback: absorb leading unmapped Verity temporary (`letVar` / `assignVar`)
          match vSlice with
          | .letVar tmpName rhs :: restV =>
              if !st.isMappedVerVar tmpName then
                (matchSingleStmt fuel' c st s restV).map fun (inner, st') =>
                  (.deadTempLet tmpName rhs inner, st')
              else none
          | .assignVar tmpName rhs :: restV =>
              if !st.isMappedVerVar tmpName then
                (matchSingleStmt fuel' c st s restV).map fun (inner, st') =>
                  (.deadTempAssign tmpName rhs inner, st')
              else none
          | _ => none

/-- Match a `List SolStmt` against `vStmts : List Stmt`. -/
def matchStmtList (fuel : Nat) (c : SolContract) (st : CertMatchState)
    (ss : List SolStmt) (vStmts : List Stmt) : Option (StmtCert × CertMatchState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match ss with
      | [] =>
          if vStmts.isEmpty then some (.nil, st)
          else
            match vStmts with
            | .letVar tmpName rhs :: restV =>
                if !st.isMappedVerVar tmpName then
                  (matchStmtList fuel' c st [] restV).map fun (rc, st') =>
                    (.deadTempLet tmpName rhs rc, st')
                else none
            | .assignVar tmpName rhs :: restV =>
                if !st.isMappedVerVar tmpName then
                  (matchStmtList fuel' c st [] restV).map fun (rc, st') =>
                    (.deadTempAssign tmpName rhs rc, st')
                else none
            | _ => none
      | [s] =>
          matchSingleStmt fuel' c st s vStmts
      | s :: rest =>
          let seqTry? :=
            (allSplits vStmts).findSome? fun (vHead, vTail) => do
              let (headCert, stMid) ← matchSingleStmt fuel' c st s vHead
              let (tailCert, stOut) ← matchStmtList fuel' c stMid rest vTail
              pure (StmtCert.seq headCert tailCert, stOut)
          match seqTry? with
          | some res => some res
          | none =>
              match vStmts with
              | .letVar tmpName rhs :: restV =>
                  if !st.isMappedVerVar tmpName then
                    (matchStmtList fuel' c st ss restV).map fun (rc, st') =>
                      (.deadTempLet tmpName rhs rc, st')
                  else none
              | .assignVar tmpName rhs :: restV =>
                  if !st.isMappedVerVar tmpName then
                    (matchStmtList fuel' c st ss restV).map fun (rc, st') =>
                      (.deadTempAssign tmpName rhs rc, st')
                  else none
              | _ => none

/-- Match `(outerStmts, innerBody?)` produced by `prepareModifiedBody` against `vStmts`. -/
def matchModifiedStmts (fuel : Nat) (c : SolContract) (st : CertMatchState)
    (outerStmts : List SolStmt) (innerBody? : Option (List SolStmt))
    (vStmts : List Stmt) : Option (StmtCert × CertMatchState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match innerBody? with
      | none => matchStmtList fuel' c st outerStmts vStmts
      | some innerBody =>
          match splitAroundPlaceholder outerStmts with
          | some (modPrefix, modSuffix) =>
              (allSplits vStmts).findSome? fun (vPre, vMidAndSuf) => do
                let (preCert, st1) ← matchStmtList fuel' c st modPrefix vPre
                (allSplits vMidAndSuf).findSome? fun (vInner, vSuf) => do
                  let (inCert, st2) ← matchStmtList fuel' c st1 innerBody vInner
                  let (sufCert, st3) ← matchStmtList fuel' c st2 modSuffix vSuf
                  pure (StmtCert.modifierWrap preCert inCert sufCert, st3)
          | none => none

end

/-- Generate a function-level equivalence certificate (`FnCert`) aligning `fn : SolFunction`
    against `vSpec : Compiler.CompilationModel.FunctionSpec`. -/
def generateFnCert
    (c : SolContract)
    (fn : SolFunction)
    (vSpec : FunctionSpec)
    (rawStorageField : String := "_verity_raw_storage") : Except String FnCert := do
  let vParams := vSpec.bindingParams
  if fn.params.length != vParams.length then
    .error s!"parameter count mismatch for '{fn.name}': SolAST has {fn.params.length}, Verity has {vParams.length}"
  let (outerStmts, innerBody?) ←
    match prepareModifiedBody c fn.modifiers fn.body with
    | some p => .ok p
    | none => .error s!"failed to resolve modifiers for '{fn.name}'"
  let (hasGuard, guardStripped) := stripNonpayableGuard fn.isPayable vSpec.body
  -- No guard in the body of a nonpayable function: the model's dispatcher checks it.
  let callvalueInDispatcher := !fn.isPayable && !hasGuard && !vSpec.isPayable
  let prologueStripped := CertChecker.stripEntryPrologue fn.params guardStripped
  let entryPrologue := prologueStripped.length != guardStripped.length
  let afterGuardBody := if entryPrologue then prologueStripped else guardStripped
  let paramBindings : List (String × String) :=
    (fn.params.zip vParams).filterMap fun (sp, vp) =>
      if sp.name.isEmpty then none else some (sp.name, vp.name)
  let initLocalMap : Std.HashMap String String :=
    paramBindings.foldl (fun m (sn, vn) => m.insert sn vn) {}
  let initSt : CertMatchState :=
    { localMap := initLocalMap, rawStorageField := rawStorageField }

  -- Estimate generous finite fuel for `SolAST` evaluation and structural matching
  let nodeEstimate :=
    countSolStmtListNodes outerStmts +
      (match innerBody? with | some ib => countSolStmtListNodes ib | none => 0)
  let matchFuel := max 128 (nodeEstimate * 4 + 64)
  let evalFuel := max 64 (nodeEstimate * 2 + 32)

  -- A void function that falls through ends in Verity's `stop` / `return ()`, which
  -- the checker strips (`voidFallthroughOk`); try the body without it as well.
  let voidCore? : Option (List Stmt) :=
    if fn.returns.isEmpty then
      match afterGuardBody.reverse with
      | .stop :: rest | .returnValues [] :: rest => some rest.reverse
      | _ => none
    else none
  let matched :=
    (matchModifiedStmts matchFuel c initSt outerStmts innerBody? afterGuardBody).orElse fun _ =>
      voidCore? >>= matchModifiedStmts matchFuel c initSt outerStmts innerBody?
  match matched with
  | some (bodyCert, _) =>
      let tags := dedupAssumedTags (collectAssumedTagsStmt bodyCert)
      .ok
        { fnName := fn.name
          fuel := evalFuel
          rawStorageField := rawStorageField
          hasNonpayableGuard := hasGuard
          callvalueInDispatcher := callvalueInDispatcher
          entryPrologue := entryPrologue
          paramBindings := paramBindings
          bodyCert := bodyCert
          assumedTags := tags }
  | none =>
      .error s!"structural certificate synthesis could not align '{fn.name}' ({outerStmts.length} SolAST top stmts vs {afterGuardBody.length} Verity stmts)"

/-- `generateFnCert`, retried with raw parameter reads (`FnCert.rawParams`) when the certificate
    it produces does not check: first all `address`/narrow parameters, then each one alone. -/
def generateFnCertBest (c : SolContract) (model : CompilationModel) (fn : SolFunction)
    (vSpec : FunctionSpec) (rawStorageField : String) : Except String FnCert :=
  let base := generateFnCert c fn vSpec rawStorageField
  let checks (fc : FnCert) : Bool := CertChecker.verifyFnCert c model fc
  match base with
  | .ok fc => if checks fc then base else tryRaw fc.fnName base checks
  | .error _ => tryRaw fn.name base checks
where
  tryRaw (name : String) (base : Except String FnCert) (checks : FnCert → Bool) :
      Except String FnCert :=
    let cands := (fn.params.filter fun p =>
      !p.name.isEmpty && !CertChecker.tyIsIdentityClean p.ty).map (·.name)
    let subsets := if cands.isEmpty then [] else cands :: (cands.map fun n => [n])
    let tries := (subsets.map (·, false)) ++ (([] :: subsets).map (·, true))
    let attempt (names : List String × Bool) : Option FnCert :=
      let probe : FnCert :=
        { fnName := name, fuel := 0, bodyCert := .nil, rawParams := names.1, foldSlots := names.2 }
      match CertChecker.retypedFn probe fn with
      | none => none
      | some fn' =>
          match generateFnCert c fn' vSpec rawStorageField with
          | .ok fc =>
              let fc' := { fc with rawParams := names.1, foldSlots := names.2 }
              if checks fc' then some fc' else none
          | .error _ => none
    match tries.findSome? attempt with
    | some fc => .ok fc
    | none => base

/-- Generate `ContractCert` across all matching entrypoints of `c` and `model`,
    returning `(cert, diagnostics)` where `diagnostics` records `(fnName, reason)` for
    any unmatched or skipped public/external entrypoints. -/
def generateContractCert
    (c : SolContract)
    (model : CompilationModel) : ContractCert × List (String × String) :=
  let rawField :=
    match model.fields.find? (·.name == "_verity_raw_storage") with
    | some f => f.name
    | none => "_verity_raw_storage"
  let (revCerts, revDiags) :=
    c.functions.foldl (init := ([], [])) fun (cAcc, dAcc) fn =>
      match model.functions.find? (·.name == fn.name) with
      | some vSpec =>
          if vSpec.isInternal && (fn.visibility == .internal_ || fn.visibility == .private_) then
            (cAcc, dAcc)
          else
            match generateFnCertBest c model fn vSpec rawField with
            | .ok fc => (fc :: cAcc, dAcc)
            | .error msg => (cAcc, (fn.name, msg) :: dAcc)
      | none =>
          if fn.visibility == .external_ || fn.visibility == .public_ then
            (cAcc, (fn.name, "no matching FunctionSpec in CompilationModel") :: dAcc)
          else
            (cAcc, dAcc)
  ({ contractName := c.name
     solcVersion := c.solcVersion
     fnCerts := revCerts.reverse },
   revDiags.reverse)

/-! ## 4. Standalone Lean 4 `ContractCert` Pretty-Printer (`renderContractCertLean`) -/

private def qStr (s : String) : String :=
  s.quote

private def renderOptStr : Option String → String
  | none => "none"
  | some s => s!"(some {qStr s})"

private def renderAssumedCategoryCode : AssumedCategory → String
  | .inlineAssembly => ".inlineAssembly"
  | .externalCall => ".externalCall"
  | .dynamicAbi => ".dynamicAbi"
  | .loop => ".loop"
  | .unresolvedInternalCall => ".unresolvedInternalCall"

private def renderProofStatusCode : Compiler.ProofStatus → String
  | .proved => ".proved"
  | .assumed => ".assumed"
  | .unchecked => ".unchecked"

private def renderAssumedTagCode (t : AssumedTag) : String :=
  s!"\{ id := {qStr t.id}, category := {renderAssumedCategoryCode t.category}, solcNodeId := {t.solcNodeId}, status := {renderProofStatusCode t.status} }"

private def renderPackedBitsCode (pb : PackedBits) : String :=
  s!"\{ offset := {pb.offset}, width := {pb.width} }"

mutual

private def renderVerityExpr : Expr → String
  | .literal n => s!"(.literal {n})"
  | .param nm => s!"(.param {qStr nm})"
  | .constructorArg idx => s!"(.constructorArg {idx})"
  | .immutable nm => s!"(.immutable {qStr nm})"
  | .storage f => s!"(.storage {qStr f})"
  | .storageAddr f => s!"(.storageAddr {qStr f})"
  | .mapping f k => s!"(.mapping {qStr f} {renderVerityExpr k})"
  | .mappingWord f k w => s!"(.mappingWord {qStr f} {renderVerityExpr k} {w})"
  | .mappingPackedWord f k w pb =>
      s!"(.mappingPackedWord {qStr f} {renderVerityExpr k} {w} {renderPackedBitsCode pb})"
  | .mapping2 f k1 k2 => s!"(.mapping2 {qStr f} {renderVerityExpr k1} {renderVerityExpr k2})"
  | .mapping2Word f k1 k2 w =>
      s!"(.mapping2Word {qStr f} {renderVerityExpr k1} {renderVerityExpr k2} {w})"
  | .mappingUint f k => s!"(.mappingUint {qStr f} {renderVerityExpr k})"
  | .mappingChain f ks => s!"(.mappingChain {qStr f} [{renderVerityExprList ks}])"
  | .structMember f k m => s!"(.structMember {qStr f} {renderVerityExpr k} {qStr m})"
  | .structMember2 f k1 k2 m =>
      s!"(.structMember2 {qStr f} {renderVerityExpr k1} {renderVerityExpr k2} {qStr m})"
  | .caller => ".caller"
  | .contractAddress => ".contractAddress"
  | .txOrigin => ".txOrigin"
  | .chainid => ".chainid"
  | .msgValue => ".msgValue"
  | .selfBalance => ".selfBalance"
  | .blockTimestamp => ".blockTimestamp"
  | .blockNumber => ".blockNumber"
  | .blobbasefee => ".blobbasefee"
  | .baseFee => ".baseFee"
  | .gasPrice => ".gasPrice"
  | .mload o => s!"(.mload {renderVerityExpr o})"
  | .tload o => s!"(.tload {renderVerityExpr o})"
  | .keccak256 o sz => s!"(.keccak256 {renderVerityExpr o} {renderVerityExpr sz})"
  | .call g t v io is oo os =>
      s!"(.call {renderVerityExpr g} {renderVerityExpr t} {renderVerityExpr v} {renderVerityExpr io} {renderVerityExpr is} {renderVerityExpr oo} {renderVerityExpr os})"
  | .staticcall g t io is oo os =>
      s!"(.staticcall {renderVerityExpr g} {renderVerityExpr t} {renderVerityExpr io} {renderVerityExpr is} {renderVerityExpr oo} {renderVerityExpr os})"
  | .delegatecall g t io is oo os =>
      s!"(.delegatecall {renderVerityExpr g} {renderVerityExpr t} {renderVerityExpr io} {renderVerityExpr is} {renderVerityExpr oo} {renderVerityExpr os})"
  | .calldatasize => ".calldatasize"
  | .calldataload o => s!"(.calldataload {renderVerityExpr o})"
  | .returndataSize => ".returndataSize"
  | .extcodesize a => s!"(.extcodesize {renderVerityExpr a})"
  | .returndataOptionalBoolAt o => s!"(.returndataOptionalBoolAt {renderVerityExpr o})"
  | .localVar nm => s!"(.localVar {qStr nm})"
  | .externalCall fn as => s!"(.externalCall {qStr fn} [{renderVerityExprList as}])"
  | .internalCall fn as => s!"(.internalCall {qStr fn} [{renderVerityExprList as}])"
  | .arrayLength nm => s!"(.arrayLength {qStr nm})"
  | .arrayElement nm i => s!"(.arrayElement {qStr nm} {renderVerityExpr i})"
  | .memoryArrayLength nm => s!"(.memoryArrayLength {qStr nm})"
  | .memoryArrayElement nm i => s!"(.memoryArrayElement {qStr nm} {renderVerityExpr i})"
  | .storageArrayLength f => s!"(.storageArrayLength {qStr f})"
  | .storageArrayElement f i => s!"(.storageArrayElement {qStr f} {renderVerityExpr i})"
  | .dynamicBytesEq l r => s!"(.dynamicBytesEq {qStr l} {qStr r})"
  | .add a b => s!"(.add {renderVerityExpr a} {renderVerityExpr b})"
  | .sub a b => s!"(.sub {renderVerityExpr a} {renderVerityExpr b})"
  | .mul a b => s!"(.mul {renderVerityExpr a} {renderVerityExpr b})"
  | .div a b => s!"(.div {renderVerityExpr a} {renderVerityExpr b})"
  | .sdiv a b => s!"(.sdiv {renderVerityExpr a} {renderVerityExpr b})"
  | .mod a b => s!"(.mod {renderVerityExpr a} {renderVerityExpr b})"
  | .smod a b => s!"(.smod {renderVerityExpr a} {renderVerityExpr b})"
  | .bitAnd a b => s!"(.bitAnd {renderVerityExpr a} {renderVerityExpr b})"
  | .bitOr a b => s!"(.bitOr {renderVerityExpr a} {renderVerityExpr b})"
  | .bitXor a b => s!"(.bitXor {renderVerityExpr a} {renderVerityExpr b})"
  | .bitNot a => s!"(.bitNot {renderVerityExpr a})"
  | .shl s v => s!"(.shl {renderVerityExpr s} {renderVerityExpr v})"
  | .shr s v => s!"(.shr {renderVerityExpr s} {renderVerityExpr v})"
  | .sar s v => s!"(.sar {renderVerityExpr s} {renderVerityExpr v})"
  | .byte i v => s!"(.byte {renderVerityExpr i} {renderVerityExpr v})"
  | .signextend i v => s!"(.signextend {renderVerityExpr i} {renderVerityExpr v})"
  | .eq a b => s!"(.eq {renderVerityExpr a} {renderVerityExpr b})"
  | .ge a b => s!"(.ge {renderVerityExpr a} {renderVerityExpr b})"
  | .gt a b => s!"(.gt {renderVerityExpr a} {renderVerityExpr b})"
  | .sgt a b => s!"(.sgt {renderVerityExpr a} {renderVerityExpr b})"
  | .lt a b => s!"(.lt {renderVerityExpr a} {renderVerityExpr b})"
  | .slt a b => s!"(.slt {renderVerityExpr a} {renderVerityExpr b})"
  | .le a b => s!"(.le {renderVerityExpr a} {renderVerityExpr b})"
  | .logicalAnd a b => s!"(.logicalAnd {renderVerityExpr a} {renderVerityExpr b})"
  | .logicalOr a b => s!"(.logicalOr {renderVerityExpr a} {renderVerityExpr b})"
  | .logicalNot a => s!"(.logicalNot {renderVerityExpr a})"
  | .ceilDiv a b => s!"(.ceilDiv {renderVerityExpr a} {renderVerityExpr b})"
  | .mulDivDown a b c => s!"(.mulDivDown {renderVerityExpr a} {renderVerityExpr b} {renderVerityExpr c})"
  | .mulDivUp a b c => s!"(.mulDivUp {renderVerityExpr a} {renderVerityExpr b} {renderVerityExpr c})"
  | .mulDiv512Down a b c =>
      s!"(.mulDiv512Down {renderVerityExpr a} {renderVerityExpr b} {renderVerityExpr c})"
  | .mulDiv512Up a b c =>
      s!"(.mulDiv512Up {renderVerityExpr a} {renderVerityExpr b} {renderVerityExpr c})"
  | .wMulDown a b => s!"(.wMulDown {renderVerityExpr a} {renderVerityExpr b})"
  | .wDivUp a b => s!"(.wDivUp {renderVerityExpr a} {renderVerityExpr b})"
  | .min a b => s!"(.min {renderVerityExpr a} {renderVerityExpr b})"
  | .max a b => s!"(.max {renderVerityExpr a} {renderVerityExpr b})"
  | .ite c t f => s!"(.ite {renderVerityExpr c} {renderVerityExpr t} {renderVerityExpr f})"
  | other => s!"({reprStr other})"

private def renderVerityExprList : List Expr → String
  | [] => ""
  | [e] => renderVerityExpr e
  | e :: rest => s!"{renderVerityExpr e}, {renderVerityExprList rest}"

end

mutual

private def renderVerityStmt : Stmt → String
  | .letVar nm v => s!"(.letVar {qStr nm} {renderVerityExpr v})"
  | .assignVar nm v => s!"(.assignVar {qStr nm} {renderVerityExpr v})"
  | .setStorage f v => s!"(.setStorage {qStr f} {renderVerityExpr v})"
  | .setStorageAddr f v => s!"(.setStorageAddr {qStr f} {renderVerityExpr v})"
  | .setStorageArrayElement f i v =>
      s!"(.setStorageArrayElement {qStr f} {renderVerityExpr i} {renderVerityExpr v})"
  | .require c msg => s!"(.require {renderVerityExpr c} {qStr msg})"
  | .requireError c en as => s!"(.requireError {renderVerityExpr c} {qStr en} [{renderVerityExprList as}])"
  | .revertError en as => s!"(.revertError {qStr en} [{renderVerityExprList as}])"
  | .panicCode c => s!"(.panicCode {renderVerityExpr c})"
  | .return v => s!"(.return {renderVerityExpr v})"
  | .returnValues vs => s!"(.returnValues [{renderVerityExprList vs}])"
  | .mstore o v => s!"(.mstore {renderVerityExpr o} {renderVerityExpr v})"
  | .tstore o v => s!"(.tstore {renderVerityExpr o} {renderVerityExpr v})"
  | .revertEmpty => ".revertEmpty"
  | .revertReturndata => ".revertReturndata"
  | .stop => ".stop"
  | .ite c t f => s!"(.ite {renderVerityExpr c} [{renderVerityStmtList t}] [{renderVerityStmtList f}])"
  | .emit ev as => s!"(.emit {qStr ev} [{renderVerityExprList as}])"
  | .externalCallBind rvs fn as =>
      let rvStr := String.intercalate ", " (rvs.map qStr)
      s!"(.externalCallBind [{rvStr}] {qStr fn} [{renderVerityExprList as}])"
  | other => s!"({reprStr other})"

private def renderVerityStmtList : List Stmt → String
  | [] => ""
  | [s] => renderVerityStmt s
  | s :: rest => s!"{renderVerityStmt s}, {renderVerityStmtList rest}"

end

mutual

private def renderExprCert : ExprCert → String
  | .lit => ".lit"
  | .var vn cl => s!"(.var {qStr vn} {cl})"
  | .immutable cl => s!"(.immutable {cl})"
  | .env => ".env"
  | .erc7201Root => ".erc7201Root"
  | .topSlot => ".topSlot"
  | .structFieldSlot bc az => s!"(.structFieldSlot {renderExprCert bc} {az})"
  | .mapIndex bc kc st cap =>
      s!"(.mapIndex {renderExprCert bc} {renderExprCert kc} {qStr st} {renderOptStr cap})"
  | .storageReadUnpacked sc cl => s!"(.storageReadUnpacked {renderExprCert sc} {cl})"
  | .storageReadPacked sc oz => s!"(.storageReadPacked {renderExprCert sc} {oz})"
  | .directStorageRead fn => s!"(.directStorageRead {qStr fn})"
  | .unOpPure ac => s!"(.unOpPure {renderExprCert ac})"
  | .unOpCheckedNeg ac dt => s!"(.unOpCheckedNeg {renderExprCert ac} {qStr dt})"
  | .binOpPure lc rc => s!"(.binOpPure {renderExprCert lc} {renderExprCert rc})"
  | .binOpCheckedArith lc rc dt aux =>
      s!"(.binOpCheckedArith {renderExprCert lc} {renderExprCert rc} {qStr dt} {renderOptStr aux})"
  | .binOpShortCircuit lc rc dt =>
      s!"(.binOpShortCircuit {renderExprCert lc} {renderExprCert rc} {qStr dt})"
  | .castScalar ac => s!"(.castScalar {renderExprCert ac})"
  | .castEnum ac dt => s!"(.castEnum {renderExprCert ac} {renderOptStr dt})"
  | .condPure cc tc fc =>
      s!"(.condPure {renderExprCert cc} {renderExprCert tc} {renderExprCert fc})"
  | .condBranch cc tc fc dt =>
      s!"(.condBranch {renderExprCert cc} {renderExprCert tc} {renderExprCert fc} {qStr dt})"
  | .internalCall acs pns rns bc =>
      let ps := String.intercalate ", " (pns.map qStr)
      let rs := String.intercalate ", " (rns.map qStr)
      s!"(.internalCall {renderExprCertList acs} [{ps}] [{rs}] {renderStmtCert "  " bc})"
  | .assumedExpr tag acs vPre vEs =>
      s!"(.assumedExpr {renderAssumedTagCode tag} {renderExprCertList acs} [{renderVerityStmtList vPre}] [{renderVerityExprList vEs}])"
  | .withDeadTempLet tn rhs inner =>
      s!"(.withDeadTempLet {qStr tn} {renderVerityExpr rhs} {renderExprCert inner})"
  | .inlinedCall inner => s!"(.inlinedCall {renderExprCert inner})"
  | .cleaned ty inner => s!"(.cleaned ({reprStr ty}) {renderExprCert inner})"

private def renderExprCertList : ExprCertList → String
  | .nil => ".nil"
  | .cons hd tl => s!"(.cons {renderExprCert hd} {renderExprCertList tl})"

private def renderStmtCert (ind : String) : StmtCert → String
  | .nil => s!"{ind}.nil"
  | .skip => s!"{ind}.skip"
  | .returnEmptyStop => s!"{ind}.returnEmptyStop"
  | .returnEmptyValues => s!"{ind}.returnEmptyValues"
  | .seq c1 c2 =>
      s!"{ind}(.seq\n{renderStmtCert (ind ++ "  ") c1}\n{renderStmtCert (ind ++ "  ") c2})"
  | .block inner =>
      s!"{ind}(.block\n{renderStmtCert (ind ++ "  ") inner})"
  | .uncheckedBlock inner =>
      s!"{ind}(.uncheckedBlock\n{renderStmtCert (ind ++ "  ") inner})"
  | .declLocalNone vn => s!"{ind}(.declLocalNone {qStr vn})"
  | .declLocalSome vn ic => s!"{ind}(.declLocalSome {qStr vn} {renderExprCert ic})"
  | .assignLocal vn rc => s!"{ind}(.assignLocal {qStr vn} {renderExprCert rc})"
  | .assignTuple vns rc =>
      let ns := String.intercalate ", " (vns.map renderOptStr)
      s!"{ind}(.assignTuple [{ns}] {renderExprCert rc})"
  | .storageWriteUnpacked sc vc =>
      s!"{ind}(.storageWriteUnpacked {renderExprCert sc} {renderExprCert vc})"
  | .inlinedVoidCall inner =>
      s!"{ind}(.inlinedVoidCall\n{renderStmtCert (ind ++ "  ") inner})"
  | .directStorageWrite f vc =>
      s!"{ind}(.directStorageWrite {qStr f} {renderExprCert vc})"
  | .storageWritePacked sc vc st ct oz =>
      s!"{ind}(.storageWritePacked {renderExprCert sc} {renderExprCert vc} {qStr st} {qStr ct} {oz})"
  | .ifStmt cc tc ec =>
      s!"{ind}(.ifStmt {renderExprCert cc}\n{renderStmtCert (ind ++ "  ") tc}\n{renderStmtCert (ind ++ "  ") ec})"
  | .reqString cc => s!"{ind}(.reqString {renderExprCert cc})"
  | .reqEmptyIte cc => s!"{ind}(.reqEmptyIte {renderExprCert cc})"
  | .revertEmpty => s!"{ind}.revertEmpty"
  | .reqErrorIte cc acs => s!"{ind}(.reqErrorIte {renderExprCert cc} {renderExprCertList acs})"
  | .reqErrorDirect cc acs => s!"{ind}(.reqErrorDirect {renderExprCert cc} {renderExprCertList acs})"
  | .revertError acs => s!"{ind}(.revertError {renderExprCertList acs})"
  | .assertStmt cc => s!"{ind}(.assertStmt {renderExprCert cc})"
  | .emitEvent acs => s!"{ind}(.emitEvent {renderExprCertList acs})"
  | .exprStmt ec => s!"{ind}(.exprStmt {renderExprCert ec})"
  | .returnSingle vc => s!"{ind}(.returnSingle {renderExprCert vc})"
  | .returnSingleValues vc => s!"{ind}(.returnSingleValues {renderExprCert vc})"
  | .returnMultiValues vcs => s!"{ind}(.returnMultiValues {renderExprCertList vcs})"
  | .modifierWrap pc ic sc =>
      s!"{ind}(.modifierWrap\n{renderStmtCert (ind ++ "  ") pc}\n{renderStmtCert (ind ++ "  ") ic}\n{renderStmtCert (ind ++ "  ") sc})"
  | .deadTempLet tn rhs rest =>
      s!"{ind}(.deadTempLet {qStr tn} {renderVerityExpr rhs}\n{renderStmtCert (ind ++ "  ") rest})"
  | .deadTempAssign tn rhs rest =>
      s!"{ind}(.deadTempAssign {qStr tn} {renderVerityExpr rhs}\n{renderStmtCert (ind ++ "  ") rest})"
  | .assumedStmt tag acs outMap vBody =>
      let om := String.intercalate ", " (outMap.map fun (a, b) => s!"({qStr a}, {qStr b})")
      s!"{ind}(.assumedStmt {renderAssumedTagCode tag} {renderExprCertList acs} [{om}] [{renderVerityStmtList vBody}])"

end

/-- Emit a standalone Lean 4 `def` file defining `defName : ContractCert` for Stage 4/5. -/
def renderContractCertLean (cert : ContractCert) (defName : String) : String :=
  let fnCertStrs :=
    cert.fnCerts.map fun fc =>
      let pbs := String.intercalate ", " (fc.paramBindings.map fun (a, b) => s!"({qStr a}, {qStr b})")
      let tags := String.intercalate ", " (fc.assumedTags.map renderAssumedTagCode)
      String.intercalate "\n"
        [ "    { fnName := " ++ qStr fc.fnName
        , s!"      fuel := {fc.fuel}"
        , s!"      rawStorageField := {qStr fc.rawStorageField}"
        , s!"      hasNonpayableGuard := {fc.hasNonpayableGuard}"
        , s!"      callvalueInDispatcher := {fc.callvalueInDispatcher}"
        , s!"      entryPrologue := {fc.entryPrologue}"
        , s!"      rawParams := [{String.intercalate ", " (fc.rawParams.map qStr)}]"
        , s!"      foldSlots := {fc.foldSlots}"
        , s!"      paramBindings := [{pbs}]"
        , s!"      bodyCert :=\n{renderStmtCert "        " fc.bodyCert}"
        , s!"      assumedTags := [{tags}] }" ]
  String.intercalate "\n"
    [ "import Compiler.Proofs.SolidityImport.SolAST.CertTypes"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "open Compiler.Proofs.SolidityImport.SolAST"
    , ""
    , s!"def {defName} : ContractCert :="
    , s!"  \{ contractName := {qStr cert.contractName}"
    , s!"    solcVersion := {qStr cert.solcVersion}"
    , s!"    fnCerts := [\n{String.intercalate ",\n" fnCertStrs}\n    ] }"
    , "" ]

/-- One `FnCert` as Lean source (the record syntax of `renderContractCertLean`). -/
def renderFnCertCode (fc : FnCert) (ind : String := "    ") : String :=
  let pbs := String.intercalate ", " (fc.paramBindings.map fun (a, b) => s!"({qStr a}, {qStr b})")
  let tags := String.intercalate ", " (fc.assumedTags.map renderAssumedTagCode)
  String.intercalate "\n"
    [ ind ++ "{ fnName := " ++ qStr fc.fnName
    , ind ++ s!"  fuel := {fc.fuel}"
    , ind ++ s!"  rawStorageField := {qStr fc.rawStorageField}"
    , ind ++ s!"  hasNonpayableGuard := {fc.hasNonpayableGuard}"
    , ind ++ s!"  callvalueInDispatcher := {fc.callvalueInDispatcher}"
    , ind ++ s!"  entryPrologue := {fc.entryPrologue}"
    , ind ++ s!"  rawParams := [{String.intercalate ", " (fc.rawParams.map qStr)}]"
    , ind ++ s!"  foldSlots := {fc.foldSlots}"
    , ind ++ s!"  paramBindings := [{pbs}]"
    , ind ++ s!"  bodyCert :=\n{renderStmtCert (ind ++ "    ") fc.bodyCert}"
    , ind ++ s!"  assumedTags := [{tags}] }" ]

def renderStmtCertCode (ind : String) (sc : StmtCert) : String := renderStmtCert ind sc

def renderExprCertListCode (l : ExprCertList) : String := renderExprCertList l

end Compiler.Proofs.SolidityImport.SolAST.CertGen
