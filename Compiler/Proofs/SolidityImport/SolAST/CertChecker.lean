import Compiler.Proofs.SolidityImport.SolAST.CertTypes
import Compiler.Proofs.SolidityImport.SolAST.StateBridge
import Compiler.Proofs.SolidityImport.SolAST.Proofs.NarrowArith
import Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout
import Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
import Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
import Compiler.Proofs.SolidityImport.SolAST.Inline
import Compiler.Proofs.SolidityImport.SolAST.Retype

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.CertChecker

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs
open Compiler.Proofs.SolidityImport.SolAST.Proofs.NarrowArith
  (cleanVerityExpr exprFreeOfLocal IsPanicStmt IsDirectCleanCast)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout
  (exprIndependentOfMemory exprIndependentOfBinding mappingSlotStmts
   packedClearMask packedWriteExpr packedWriteExprOffsetZero packedWritePrecleanedExpr
   packedStorageWriteStmts packedStorageWriteDirectStmts)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
  (verityNeqZero zipTupleAssignStmts TupleTargetsAligned ValidCustomError)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
  (stmtListAssignedVars stmtHasPlaceholder stmtListHasPlaceholder)

/-!
# Stage 3 Kernel-Checked Certificate Validator (`CertChecker`)

Total, structurally recursive, decidable boolean validator (`verifyExprCert`,
`verifyExprMultiCert`, `verifyExprCertList`, `verifyStmtCert`, `verifyFnCert`,
`verifySolAstCert`) checking equivalence certificates between `SolAST` and
Verity `CompilationModel`.

Crucial security invariants enforced syntactically and proved in `CertSound.lean`:
1. **Anti-cheating trust boundary**: `ExprCert.assumedExpr` is accepted ONLY on
   `SolExpr.assumedExpr` with matching `AssumedTag` and `.assumed` status;
   `StmtCert.assumedStmt` is accepted ONLY on `[SolStmt.assumedStmt ...]` with
   matching `AssumedTag` and `.assumed` status. Every core Solidity AST node is
   unconditionally rejected by assumed rules.
2. **Exact trust manifest**: `fc.assumedTags == collectAssumedTagsStmt fc.bodyCert`
   and every tag has `status == .assumed`.
-/

/-! ## 1. Executable Finite `LocalBindings` & Soundness Bridges to `LocalMap` -/

/-- Executable finite counterpart of `LocalMap` (`(solName, verName)` pairs). -/
abbrev LocalBindings := List (String × String)

namespace LocalBindings

def empty : LocalBindings := []

def lookup (b : LocalBindings) (solName : String) : Option String :=
  (b.find? (fun p => p.1 == solName)).map Prod.snd

def toLocalMap (b : LocalBindings) : LocalMap :=
  b.lookup

def erase : LocalBindings → String → LocalBindings
  | [], _ => []
  | (s, v) :: rest, solName =>
      if s == solName then erase rest solName else (s, v) :: erase rest solName

def insert (b : LocalBindings) (solName verName : String) : LocalBindings :=
  (solName, verName) :: b.erase solName

def disjointTarget (b : LocalBindings) (verName : String) : Bool :=
  b.all (fun p => p.2 != verName)

def noDupDomain : LocalBindings → Bool
  | [] => true
  | (s, _) :: rest => rest.all (fun p => p.1 != s) && noDupDomain rest

def noDupRange : LocalBindings → Bool
  | [] => true
  | (_, v) :: rest => rest.all (fun p => p.2 != v) && noDupRange rest

def injectiveOn (b : LocalBindings) : Bool :=
  noDupDomain b && noDupRange b

def inter (b1 b2 : LocalBindings) : LocalBindings :=
  if b1 == b2 then
    b1
  else
    b1.filter (fun p => lookup b1 p.1 == some p.2 && lookup b2 p.1 == some p.2)

@[simp] theorem toLocalMap_empty : toLocalMap [] = LocalMap.empty := rfl

@[simp] theorem lookup_nil (s : String) : lookup [] s = none := rfl

theorem lookup_cons (solName verName query : String) (rest : LocalBindings) :
    lookup ((solName, verName) :: rest) query =
      if query = solName then some verName else lookup rest query := by
  unfold lookup
  by_cases h : query = solName
  · subst h
    simp
  · have hBeq : (solName == query) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [h, hBeq]

theorem lookup_erase :
    ∀ (b : LocalBindings) (solName query : String),
      lookup (erase b solName) query =
        if query = solName then none else lookup b query
  | [], solName, query => by
      by_cases h : query = solName <;> simp [erase, lookup, h]
  | (s, v) :: rest, solName, query => by
      have ih := lookup_erase rest solName query
      by_cases hs : s = solName
      · subst hs
        simp only [erase, beq_self_eq_true, ↓reduceIte, ih, lookup_cons]
        by_cases hq : query = s <;> simp [hq]
      · have hBeq : (s == solName) = false := beq_eq_false_iff_ne.mpr hs
        simp only [erase, hBeq, Bool.false_eq_true, ↓reduceIte, lookup_cons, ih]
        by_cases hq : query = solName
        · subst hq
          have hNe : query ≠ s := Ne.symm hs
          simp [hNe]
        · by_cases hqs : query = s <;> simp [hq, hqs, hs]

@[simp] theorem toLocalMap_erase (b : LocalBindings) (solName : String) :
    (b.erase solName).toLocalMap = b.toLocalMap.erase solName := by
  funext query
  simp [toLocalMap, LocalMap.erase, lookup_erase]

@[simp] theorem toLocalMap_insert (b : LocalBindings) (solName verName : String) :
    (b.insert solName verName).toLocalMap = b.toLocalMap.insert solName verName := by
  funext query
  simp only [insert, toLocalMap, LocalMap.insert, lookup_cons]
  by_cases h : query = solName
  · simp [h]
  · simp [h, lookup_erase]

theorem mem_of_lookup_some :
    ∀ {b : LocalBindings} {solName verName : String},
      lookup b solName = some verName → (solName, verName) ∈ b
  | [], _, _, h => by simp [lookup] at h
  | (s, v) :: rest, solName, verName, h => by
      rw [lookup_cons] at h
      by_cases hs : solName = s
      · subst hs
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.Mem.head rest
      · simp only [hs, ↓reduceIte] at h
        exact List.Mem.tail _ (mem_of_lookup_some h)

theorem disjointTarget_sound {b : LocalBindings} {verName : String}
    (h : b.disjointTarget verName = true) :
    b.toLocalMap.disjointTarget verName := by
  intro solName hSome
  have hMem := mem_of_lookup_some hSome
  unfold disjointTarget at h
  rw [List.all_eq_true] at h
  have hNe := h (solName, verName) hMem
  simp at hNe

theorem noDupRange_injectiveOn :
    ∀ {b : LocalBindings}, noDupRange b = true → b.toLocalMap.injectiveOn
  | [], _, s1, _, _, h1, _ => by simp [toLocalMap, lookup] at h1
  | (s, v) :: rest, hRange, s1, s2, w, h1, h2 => by
      simp only [noDupRange, Bool.and_eq_true] at hRange
      rcases hRange with ⟨hAll, hRest⟩
      change lookup ((s, v) :: rest) s1 = some w at h1
      change lookup ((s, v) :: rest) s2 = some w at h2
      rw [lookup_cons] at h1 h2
      by_cases e1 : s1 = s <;> by_cases e2 : s2 = s
      · exact e1.trans e2.symm
      · subst e1
        simp only [↓reduceIte, Option.some.injEq] at h1
        subst h1
        simp only [e2, ↓reduceIte] at h2
        have hMem := mem_of_lookup_some h2
        rw [List.all_eq_true] at hAll
        have hNe := hAll (s2, v) hMem
        simp at hNe
      · subst e2
        simp only [↓reduceIte, Option.some.injEq] at h2
        subst h2
        simp only [e1, ↓reduceIte] at h1
        have hMem := mem_of_lookup_some h1
        rw [List.all_eq_true] at hAll
        have hNe := hAll (s1, v) hMem
        simp at hNe
      · simp only [e1, ↓reduceIte] at h1
        simp only [e2, ↓reduceIte] at h2
        exact noDupRange_injectiveOn hRest s1 s2 w h1 h2

theorem injectiveOn_sound {b : LocalBindings} (h : b.injectiveOn = true) :
    b.toLocalMap.injectiveOn := by
  simp only [injectiveOn, Bool.and_eq_true] at h
  exact noDupRange_injectiveOn h.2

theorem inter_submap_left (b1 b2 : LocalBindings) :
    ControlFlow.LocalMap.Submap (b1.inter b2).toLocalMap b1.toLocalMap := by
  intro solName verName hSome
  unfold inter at hSome
  by_cases hEq : (b1 == b2) = true
  · rw [if_pos hEq] at hSome
    exact hSome
  · rw [if_neg hEq] at hSome
    have hMem := List.mem_filter.mp (mem_of_lookup_some hSome)
    simp only [Bool.and_eq_true, beq_iff_eq] at hMem
    exact hMem.2.1

theorem inter_submap_right (b1 b2 : LocalBindings) :
    ControlFlow.LocalMap.Submap (b1.inter b2).toLocalMap b2.toLocalMap := by
  intro solName verName hSome
  unfold inter at hSome
  by_cases hEq : (b1 == b2) = true
  · rw [if_pos hEq] at hSome
    have hEqList : b1 = b2 := eq_of_beq hEq
    subst hEqList
    exact hSome
  · rw [if_neg hEq] at hSome
    have hMem := List.mem_filter.mp (mem_of_lookup_some hSome)
    simp only [Bool.and_eq_true, beq_iff_eq] at hMem
    exact hMem.2.2

/-- Build parameter `LocalBindings` in the exact insertion order of `StateBridge.paramsLocalMap`. -/
def buildParamsBindings (acc : LocalBindings) : List SolParam → List String → LocalBindings
  | [], _ => acc
  | _, [] => acc
  | p :: ps, vName :: vNames =>
      let acc' := if p.name.isEmpty then acc else acc.insert p.name vName
      buildParamsBindings acc' ps vNames

theorem toLocalMap_buildParamsBindings :
    ∀ (ps : List SolParam) (vs : List String) (acc : LocalBindings),
      (buildParamsBindings acc ps vs).toLocalMap =
        paramsLocalMap acc.toLocalMap ps vs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, acc => by
      simp only [buildParamsBindings, paramsLocalMap]
      by_cases h : p.name.isEmpty
      · simp [h, toLocalMap_buildParamsBindings ps vs acc]
      · simp [h, toLocalMap_buildParamsBindings ps vs (acc.insert p.name v)]

end LocalBindings

/-! ## 2. Total Structural Equality & Soundness Helpers (`ParamType`, `ErrorDef`, `Expr`, `Stmt`) -/

mutual
def paramTypeEq (a b : ParamType) : Bool :=
  match a with
  | .uint256 => match b with | .uint256 => true | _ => false
  | .int256 => match b with | .int256 => true | _ => false
  | .uint8 => match b with | .uint8 => true | _ => false
  | .uint16 => match b with | .uint16 => true | _ => false
  | .address => match b with | .address => true | _ => false
  | .bool => match b with | .bool => true | _ => false
  | .bytes32 => match b with | .bytes32 => true | _ => false
  | .string => match b with | .string => true | _ => false
  | .bytes => match b with | .bytes => true | _ => false
  | .uintN x => match b with | .uintN y => x == y | _ => false
  | .intN x => match b with | .intN y => x == y | _ => false
  | .bytesN x => match b with | .bytesN y => x == y | _ => false
  | .tuple xs => match b with | .tuple ys => paramTypeListEq xs ys | _ => false
  | .array x => match b with | .array y => paramTypeEq x y | _ => false
  | .fixedArray x n1 =>
      match b with | .fixedArray y n2 => paramTypeEq x y && n1 == n2 | _ => false
  | .adt n1 m1 => match b with | .adt n2 m2 => n1 == n2 && m1 == m2 | _ => false
  | .newtypeOf n1 t1 =>
      match b with | .newtypeOf n2 t2 => n1 == n2 && paramTypeEq t1 t2 | _ => false

def paramTypeListEq (xs ys : List ParamType) : Bool :=
  match xs with
  | [] => ys.isEmpty
  | x :: xr =>
      match ys with
      | [] => false
      | y :: yr => paramTypeEq x y && paramTypeListEq xr yr
end

mutual
theorem paramTypeEq_eq : ∀ (a b : ParamType), paramTypeEq a b = true → a = b
  | .uint256, b, h => by cases b <;> first | rfl | cases h
  | .int256, b, h => by cases b <;> first | rfl | cases h
  | .uint8, b, h => by cases b <;> first | rfl | cases h
  | .uint16, b, h => by cases b <;> first | rfl | cases h
  | .address, b, h => by cases b <;> first | rfl | cases h
  | .bool, b, h => by cases b <;> first | rfl | cases h
  | .bytes32, b, h => by cases b <;> first | rfl | cases h
  | .string, b, h => by cases b <;> first | rfl | cases h
  | .bytes, b, h => by cases b <;> first | rfl | cases h
  | .uintN x, b, h => by
      cases b <;> try cases h
      simp only [paramTypeEq, beq_iff_eq] at h; rw [h]
  | .intN x, b, h => by
      cases b <;> try cases h
      simp only [paramTypeEq, beq_iff_eq] at h; rw [h]
  | .bytesN x, b, h => by
      cases b <;> try cases h
      simp only [paramTypeEq, beq_iff_eq] at h; rw [h]
  | .tuple xs, b, h => by
      cases b with
      | tuple ys => simp only [paramTypeEq] at h; rw [paramTypeListEq_eq xs ys h]
      | _ => cases h
  | .array x, b, h => by
      cases b with
      | array y => simp only [paramTypeEq] at h; rw [paramTypeEq_eq x y h]
      | _ => cases h
  | .fixedArray x n1, b, h => by
      cases b with
      | fixedArray y n2 =>
          simp only [paramTypeEq, Bool.and_eq_true, beq_iff_eq] at h
          rw [paramTypeEq_eq x y h.1, h.2]
      | _ => cases h
  | .adt n1 m1, b, h => by
      cases b <;> try cases h
      simp only [paramTypeEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .newtypeOf n1 t1, b, h => by
      cases b with
      | newtypeOf n2 t2 =>
          simp only [paramTypeEq, Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1, paramTypeEq_eq t1 t2 h.2]
      | _ => cases h

theorem paramTypeListEq_eq :
    ∀ (xs ys : List ParamType), paramTypeListEq xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> first | rfl | cases h
  | x :: xr, ys, h => by
      cases ys with
      | nil => cases h
      | cons y yr =>
          simp only [paramTypeListEq, Bool.and_eq_true] at h
          rw [paramTypeEq_eq x y h.1, paramTypeListEq_eq xr yr h.2]
end

def errorDefEq (a b : ErrorDef) : Bool :=
  a.name == b.name && paramTypeListEq a.params b.params

def errorDefListEq : List ErrorDef → List ErrorDef → Bool
  | [], [] => true
  | x :: xs, y :: ys => errorDefEq x y && errorDefListEq xs ys
  | _, _ => false

theorem errorDefEq_eq {a b : ErrorDef} (h : errorDefEq a b = true) : a = b := by
  cases a; cases b
  simp only [errorDefEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, paramTypeListEq_eq _ _ h.2]

theorem errorDefListEq_eq : ∀ {xs ys : List ErrorDef}, errorDefListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [errorDefListEq, Bool.and_eq_true] at h
      rw [errorDefEq_eq h.1, errorDefListEq_eq h.2]

/-- Decimal digit tag constructor so `RawTree` pattern matching compiles to pure 10-way `casesOn`
    (zero `OfNat`/`BEq` cascades and O(1) kernel iota-reduction). -/
inductive DecDigit where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
  deriving DecidableEq

/-- Compact canonical syntax tree with `DecidableEq` for O(N) total equality on `Expr`/`Stmt`. -/
inductive RawTree where
  | leaf (hi lo : DecDigit) (nats : List Nat) (strs : List String)
  | pair (l r : RawTree)
  deriving DecidableEq

mutual
def encodeExpr? : Expr → Option RawTree
  | .literal x => some (.leaf .d0 .d1 [x] [])
  | .param x => some (.leaf .d0 .d2 [] [x])
  | .constructorArg x => some (.leaf .d0 .d3 [x] [])
  | .immutable x => some (.leaf .d0 .d4 [] [x])
  | .storage x => some (.leaf .d0 .d5 [] [x])
  | .storageAddr x => some (.leaf .d0 .d6 [] [x])
  | .localVar x => some (.leaf .d0 .d7 [] [x])
  | .arrayLength x => some (.leaf .d0 .d8 [] [x])
  | .memoryArrayLength x => some (.leaf .d0 .d9 [] [x])
  | .storageArrayLength x => some (.leaf .d1 .d0 [] [x])
  | .dynamicBytesEq l r => some (.leaf .d1 .d1 [] [l, r])
  | .caller => some (.leaf .d1 .d2 [] [])
  | .contractAddress => some (.leaf .d1 .d3 [] [])
  | .txOrigin => some (.leaf .d1 .d4 [] [])
  | .chainid => some (.leaf .d1 .d5 [] [])
  | .msgValue => some (.leaf .d1 .d6 [] [])
  | .selfBalance => some (.leaf .d1 .d7 [] [])
  | .blockTimestamp => some (.leaf .d1 .d8 [] [])
  | .blockNumber => some (.leaf .d1 .d9 [] [])
  | .blobbasefee => some (.leaf .d2 .d0 [] [])
  | .baseFee => some (.leaf .d2 .d1 [] [])
  | .gasPrice => some (.leaf .d2 .d2 [] [])
  | .calldatasize => some (.leaf .d2 .d3 [] [])
  | .returndataSize => some (.leaf .d2 .d4 [] [])
  | .mload a => match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d0 [] []) ta) | none => none
  | .tload a => match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d1 [] []) ta) | none => none
  | .calldataload a => match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d2 [] []) ta) | none => none
  | .extcodesize a => match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d3 [] []) ta) | none => none
  | .returndataOptionalBoolAt a =>
      match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d4 [] []) ta) | none => none
  | .bitNot a => match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d5 [] []) ta) | none => none
  | .logicalNot a => match encodeExpr? a with | some ta => some (.pair (.leaf .d3 .d6 [] []) ta) | none => none
  | .mapping f k => match encodeExpr? k with | some tk => some (.pair (.leaf .d3 .d7 [] [f]) tk) | none => none
  | .mappingWord f k o =>
      match encodeExpr? k with | some tk => some (.pair (.leaf .d3 .d8 [o] [f]) tk) | none => none
  | .mappingPackedWord f k o p =>
      match encodeExpr? k with
      | some tk => some (.pair (.leaf .d3 .d9 [o, p.offset, p.width] [f]) tk)
      | none => none
  | .mappingUint f k => match encodeExpr? k with | some tk => some (.pair (.leaf .d4 .d0 [] [f]) tk) | none => none
  | .structMember f k m =>
      match encodeExpr? k with | some tk => some (.pair (.leaf .d4 .d1 [] [f, m]) tk) | none => none
  | .arrayElement n i => match encodeExpr? i with | some ti => some (.pair (.leaf .d4 .d2 [] [n]) ti) | none => none
  | .memoryArrayElement n i =>
      match encodeExpr? i with | some ti => some (.pair (.leaf .d4 .d3 [] [n]) ti) | none => none
  | .storageArrayElement f i =>
      match encodeExpr? i with | some ti => some (.pair (.leaf .d4 .d4 [] [f]) ti) | none => none
  | .keccak256 a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d0 [] []) (.pair ta tb)) | _, _ => none
  | .add a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d1 [] []) (.pair ta tb)) | _, _ => none
  | .sub a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d2 [] []) (.pair ta tb)) | _, _ => none
  | .mul a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d3 [] []) (.pair ta tb)) | _, _ => none
  | .div a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d4 [] []) (.pair ta tb)) | _, _ => none
  | .sdiv a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d5 [] []) (.pair ta tb)) | _, _ => none
  | .mod a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d6 [] []) (.pair ta tb)) | _, _ => none
  | .smod a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d7 [] []) (.pair ta tb)) | _, _ => none
  | .bitAnd a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d8 [] []) (.pair ta tb)) | _, _ => none
  | .bitOr a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d5 .d9 [] []) (.pair ta tb)) | _, _ => none
  | .bitXor a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d0 [] []) (.pair ta tb)) | _, _ => none
  | .shl a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d1 [] []) (.pair ta tb)) | _, _ => none
  | .shr a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d2 [] []) (.pair ta tb)) | _, _ => none
  | .sar a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d3 [] []) (.pair ta tb)) | _, _ => none
  | .byte a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d4 [] []) (.pair ta tb)) | _, _ => none
  | .signextend a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d5 [] []) (.pair ta tb)) | _, _ => none
  | .eq a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d6 [] []) (.pair ta tb)) | _, _ => none
  | .ge a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d7 [] []) (.pair ta tb)) | _, _ => none
  | .gt a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d8 [] []) (.pair ta tb)) | _, _ => none
  | .sgt a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d6 .d9 [] []) (.pair ta tb)) | _, _ => none
  | .lt a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d0 [] []) (.pair ta tb)) | _, _ => none
  | .slt a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d1 [] []) (.pair ta tb)) | _, _ => none
  | .le a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d2 [] []) (.pair ta tb)) | _, _ => none
  | .logicalAnd a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d3 [] []) (.pair ta tb)) | _, _ => none
  | .logicalOr a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d4 [] []) (.pair ta tb)) | _, _ => none
  | .ceilDiv a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d5 [] []) (.pair ta tb)) | _, _ => none
  | .wMulDown a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d6 [] []) (.pair ta tb)) | _, _ => none
  | .wDivUp a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d7 [] []) (.pair ta tb)) | _, _ => none
  | .min a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d8 [] []) (.pair ta tb)) | _, _ => none
  | .max a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d7 .d9 [] []) (.pair ta tb)) | _, _ => none
  | .mapping2 f a b =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d8 .d0 [] [f]) (.pair ta tb)) | _, _ => none
  | .mapping2Word f a b o =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d8 .d1 [o] [f]) (.pair ta tb)) | _, _ => none
  | .structMember2 f a b m =>
      match encodeExpr? a, encodeExpr? b with
      | some ta, some tb => some (.pair (.leaf .d8 .d2 [] [f, m]) (.pair ta tb)) | _, _ => none
  | .mulDivDown a b c =>
      match encodeExpr? a, encodeExpr? b, encodeExpr? c with
      | some ta, some tb, some tc => some (.pair (.leaf .d8 .d3 [] []) (.pair ta (.pair tb tc)))
      | _, _, _ => none
  | .mulDivUp a b c =>
      match encodeExpr? a, encodeExpr? b, encodeExpr? c with
      | some ta, some tb, some tc => some (.pair (.leaf .d8 .d4 [] []) (.pair ta (.pair tb tc)))
      | _, _, _ => none
  | .ite a b c =>
      match encodeExpr? a, encodeExpr? b, encodeExpr? c with
      | some ta, some tb, some tc => some (.pair (.leaf .d8 .d5 [] []) (.pair ta (.pair tb tc)))
      | _, _, _ => none
  | .staticcall g t io is oo os =>
      match encodeExpr? g, encodeExpr? t, encodeExpr? io, encodeExpr? is, encodeExpr? oo, encodeExpr? os with
      | some tg, some tt, some tio, some tis, some too, some tos =>
          some (.pair (.leaf .d8 .d6 [] []) (.pair tg (.pair tt (.pair tio (.pair tis (.pair too tos))))))
      | _, _, _, _, _, _ => none
  | .delegatecall g t io is oo os =>
      match encodeExpr? g, encodeExpr? t, encodeExpr? io, encodeExpr? is, encodeExpr? oo, encodeExpr? os with
      | some tg, some tt, some tio, some tis, some too, some tos =>
          some (.pair (.leaf .d8 .d7 [] []) (.pair tg (.pair tt (.pair tio (.pair tis (.pair too tos))))))
      | _, _, _, _, _, _ => none
  | .call g t v io is oo os =>
      match encodeExpr? g, encodeExpr? t, encodeExpr? v, encodeExpr? io, encodeExpr? is, encodeExpr? oo, encodeExpr? os with
      | some tg, some tt, some tv, some tio, some tis, some too, some tos =>
          some (.pair (.leaf .d8 .d8 [] []) (.pair tg (.pair tt (.pair tv (.pair tio (.pair tis (.pair too tos)))))))
      | _, _, _, _, _, _, _ => none
  | .mappingChain f ks =>
      match encodeExprList? ks with
      | some tks => some (.pair (.leaf .d9 .d0 [] [f]) tks)
      | none => none
  | .externalCall n as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d9 .d1 [] [n]) tas)
      | none => none
  | .internalCall n as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d9 .d2 [] [n]) tas)
      | none => none
  | _ => none

def encodeExprList? : List Expr → Option RawTree
  | [] => some (.leaf .d0 .d0 [] [])
  | x :: xr =>
      match encodeExpr? x, encodeExprList? xr with
      | some tx, some txr => some (.pair tx txr)
      | _, _ => none
end

mutual
def decodeExpr : RawTree → Option Expr
  | .leaf .d0 .d1 [x] [] => some (.literal x)
  | .leaf .d0 .d2 [] [x] => some (.param x)
  | .leaf .d0 .d3 [x] [] => some (.constructorArg x)
  | .leaf .d0 .d4 [] [x] => some (.immutable x)
  | .leaf .d0 .d5 [] [x] => some (.storage x)
  | .leaf .d0 .d6 [] [x] => some (.storageAddr x)
  | .leaf .d0 .d7 [] [x] => some (.localVar x)
  | .leaf .d0 .d8 [] [x] => some (.arrayLength x)
  | .leaf .d0 .d9 [] [x] => some (.memoryArrayLength x)
  | .leaf .d1 .d0 [] [x] => some (.storageArrayLength x)
  | .leaf .d1 .d1 [] [l, r] => some (.dynamicBytesEq l r)
  | .leaf .d1 .d2 [] [] => some .caller
  | .leaf .d1 .d3 [] [] => some .contractAddress
  | .leaf .d1 .d4 [] [] => some .txOrigin
  | .leaf .d1 .d5 [] [] => some .chainid
  | .leaf .d1 .d6 [] [] => some .msgValue
  | .leaf .d1 .d7 [] [] => some .selfBalance
  | .leaf .d1 .d8 [] [] => some .blockTimestamp
  | .leaf .d1 .d9 [] [] => some .blockNumber
  | .leaf .d2 .d0 [] [] => some .blobbasefee
  | .leaf .d2 .d1 [] [] => some .baseFee
  | .leaf .d2 .d2 [] [] => some .gasPrice
  | .leaf .d2 .d3 [] [] => some .calldatasize
  | .leaf .d2 .d4 [] [] => some .returndataSize
  | .pair (.leaf .d3 .d0 [] []) ta => (decodeExpr ta).map .mload
  | .pair (.leaf .d3 .d1 [] []) ta => (decodeExpr ta).map .tload
  | .pair (.leaf .d3 .d2 [] []) ta => (decodeExpr ta).map .calldataload
  | .pair (.leaf .d3 .d3 [] []) ta => (decodeExpr ta).map .extcodesize
  | .pair (.leaf .d3 .d4 [] []) ta => (decodeExpr ta).map .returndataOptionalBoolAt
  | .pair (.leaf .d3 .d5 [] []) ta => (decodeExpr ta).map .bitNot
  | .pair (.leaf .d3 .d6 [] []) ta => (decodeExpr ta).map .logicalNot
  | .pair (.leaf .d3 .d7 [] [f]) tk => (decodeExpr tk).map (.mapping f)
  | .pair (.leaf .d3 .d8 [o] [f]) tk => (decodeExpr tk).map (fun k => .mappingWord f k o)
  | .pair (.leaf .d3 .d9 [o, po, pw] [f]) tk =>
      (decodeExpr tk).map (fun k => .mappingPackedWord f k o { offset := po, width := pw })
  | .pair (.leaf .d4 .d0 [] [f]) tk => (decodeExpr tk).map (.mappingUint f)
  | .pair (.leaf .d4 .d1 [] [f, m]) tk => (decodeExpr tk).map (fun k => .structMember f k m)
  | .pair (.leaf .d4 .d2 [] [n]) ti => (decodeExpr ti).map (.arrayElement n)
  | .pair (.leaf .d4 .d3 [] [n]) ti => (decodeExpr ti).map (.memoryArrayElement n)
  | .pair (.leaf .d4 .d4 [] [f]) ti => (decodeExpr ti).map (.storageArrayElement f)
  | .pair (.leaf .d5 .d0 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.keccak256 a b) | _, _ => none
  | .pair (.leaf .d5 .d1 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.add a b) | _, _ => none
  | .pair (.leaf .d5 .d2 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.sub a b) | _, _ => none
  | .pair (.leaf .d5 .d3 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.mul a b) | _, _ => none
  | .pair (.leaf .d5 .d4 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.div a b) | _, _ => none
  | .pair (.leaf .d5 .d5 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.sdiv a b) | _, _ => none
  | .pair (.leaf .d5 .d6 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.mod a b) | _, _ => none
  | .pair (.leaf .d5 .d7 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.smod a b) | _, _ => none
  | .pair (.leaf .d5 .d8 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.bitAnd a b) | _, _ => none
  | .pair (.leaf .d5 .d9 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.bitOr a b) | _, _ => none
  | .pair (.leaf .d6 .d0 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.bitXor a b) | _, _ => none
  | .pair (.leaf .d6 .d1 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.shl a b) | _, _ => none
  | .pair (.leaf .d6 .d2 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.shr a b) | _, _ => none
  | .pair (.leaf .d6 .d3 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.sar a b) | _, _ => none
  | .pair (.leaf .d6 .d4 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.byte a b) | _, _ => none
  | .pair (.leaf .d6 .d5 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.signextend a b) | _, _ => none
  | .pair (.leaf .d6 .d6 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.eq a b) | _, _ => none
  | .pair (.leaf .d6 .d7 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.ge a b) | _, _ => none
  | .pair (.leaf .d6 .d8 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.gt a b) | _, _ => none
  | .pair (.leaf .d6 .d9 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.sgt a b) | _, _ => none
  | .pair (.leaf .d7 .d0 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.lt a b) | _, _ => none
  | .pair (.leaf .d7 .d1 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.slt a b) | _, _ => none
  | .pair (.leaf .d7 .d2 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.le a b) | _, _ => none
  | .pair (.leaf .d7 .d3 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.logicalAnd a b) | _, _ => none
  | .pair (.leaf .d7 .d4 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.logicalOr a b) | _, _ => none
  | .pair (.leaf .d7 .d5 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.ceilDiv a b) | _, _ => none
  | .pair (.leaf .d7 .d6 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.wMulDown a b) | _, _ => none
  | .pair (.leaf .d7 .d7 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.wDivUp a b) | _, _ => none
  | .pair (.leaf .d7 .d8 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.min a b) | _, _ => none
  | .pair (.leaf .d7 .d9 [] []) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.max a b) | _, _ => none
  | .pair (.leaf .d8 .d0 [] [f]) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.mapping2 f a b) | _, _ => none
  | .pair (.leaf .d8 .d1 [o] [f]) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.mapping2Word f a b o) | _, _ => none
  | .pair (.leaf .d8 .d2 [] [f, m]) (.pair ta tb) =>
      match decodeExpr ta, decodeExpr tb with | some a, some b => some (.structMember2 f a b m) | _, _ => none
  | .pair (.leaf .d8 .d3 [] []) (.pair ta (.pair tb tc)) =>
      match decodeExpr ta, decodeExpr tb, decodeExpr tc with
      | some a, some b, some c => some (.mulDivDown a b c) | _, _, _ => none
  | .pair (.leaf .d8 .d4 [] []) (.pair ta (.pair tb tc)) =>
      match decodeExpr ta, decodeExpr tb, decodeExpr tc with
      | some a, some b, some c => some (.mulDivUp a b c) | _, _, _ => none
  | .pair (.leaf .d8 .d5 [] []) (.pair ta (.pair tb tc)) =>
      match decodeExpr ta, decodeExpr tb, decodeExpr tc with
      | some a, some b, some c => some (.ite a b c) | _, _, _ => none
  | .pair (.leaf .d8 .d6 [] []) (.pair tg (.pair tt (.pair tio (.pair tis (.pair too tos))))) =>
      match decodeExpr tg, decodeExpr tt, decodeExpr tio, decodeExpr tis, decodeExpr too, decodeExpr tos with
      | some g, some t, some io, some is, some oo, some os => some (.staticcall g t io is oo os)
      | _, _, _, _, _, _ => none
  | .pair (.leaf .d8 .d7 [] []) (.pair tg (.pair tt (.pair tio (.pair tis (.pair too tos))))) =>
      match decodeExpr tg, decodeExpr tt, decodeExpr tio, decodeExpr tis, decodeExpr too, decodeExpr tos with
      | some g, some t, some io, some is, some oo, some os => some (.delegatecall g t io is oo os)
      | _, _, _, _, _, _ => none
  | .pair (.leaf .d8 .d8 [] []) (.pair tg (.pair tt (.pair tv (.pair tio (.pair tis (.pair too tos)))))) =>
      match decodeExpr tg, decodeExpr tt, decodeExpr tv, decodeExpr tio, decodeExpr tis, decodeExpr too, decodeExpr tos with
      | some g, some t, some v, some io, some is, some oo, some os => some (.call g t v io is oo os)
      | _, _, _, _, _, _, _ => none
  | .pair (.leaf .d9 .d0 [] [f]) tks => (decodeExprList tks).map (.mappingChain f)
  | .pair (.leaf .d9 .d1 [] [n]) tas => (decodeExprList tas).map (.externalCall n)
  | .pair (.leaf .d9 .d2 [] [n]) tas => (decodeExprList tas).map (.internalCall n)
  | _ => none

def decodeExprList : RawTree → Option (List Expr)
  | .leaf .d0 .d0 [] [] => some []
  | .pair tx txr =>
      match decodeExpr tx, decodeExprList txr with
      | some x, some xr => some (x :: xr)
      | _, _ => none
  | _ => none
end

mutual
theorem decode_encodeExpr : ∀ (e : Expr) {t : RawTree}, encodeExpr? e = some t → decodeExpr t = some e
  | .literal _, _, h | .param _, _, h | .constructorArg _, _, h | .immutable _, _, h
  | .storage _, _, h | .storageAddr _, _, h | .localVar _, _, h | .arrayLength _, _, h
  | .memoryArrayLength _, _, h | .storageArrayLength _, _, h | .dynamicBytesEq _ _, _, h
  | .caller, _, h | .contractAddress, _, h | .txOrigin, _, h | .chainid, _, h
  | .msgValue, _, h | .selfBalance, _, h | .blockTimestamp, _, h | .blockNumber, _, h
  | .blobbasefee, _, h | .baseFee, _, h | .gasPrice, _, h | .calldatasize, _, h
  | .returndataSize, _, h => by
      injection h with h; subst h; rfl
  | .mload a, _, h | .tload a, _, h | .calldataload a, _, h | .extcodesize a, _, h
  | .returndataOptionalBoolAt a, _, h | .bitNot a, _, h | .logicalNot a, _, h
  | .mapping _ a, _, h | .mappingWord _ a _, _, h | .mappingUint _ a, _, h
  | .structMember _ a _, _, h | .arrayElement _ a, _, h | .memoryArrayElement _ a, _, h
  | .storageArrayElement _ a, _, h => by
      dsimp only [encodeExpr?] at h
      cases ha : encodeExpr? a with
      | none => rw [ha] at h; cases h
      | some ta =>
          rw [ha] at h; injection h with h; subst h
          dsimp only [decodeExpr]
          rw [decode_encodeExpr a ha]; rfl
  | .mappingPackedWord _ k _ p, _, h => by
      cases p
      dsimp only [encodeExpr?] at h
      cases hk : encodeExpr? k with
      | none => rw [hk] at h; cases h
      | some tk =>
          rw [hk] at h; injection h with h; subst h
          dsimp only [decodeExpr]
          rw [decode_encodeExpr k hk]; rfl
  | .keccak256 a b, _, h | .add a b, _, h | .sub a b, _, h | .mul a b, _, h
  | .div a b, _, h | .sdiv a b, _, h | .mod a b, _, h | .smod a b, _, h
  | .bitAnd a b, _, h | .bitOr a b, _, h | .bitXor a b, _, h | .shl a b, _, h
  | .shr a b, _, h | .sar a b, _, h | .byte a b, _, h | .signextend a b, _, h
  | .eq a b, _, h | .ge a b, _, h | .gt a b, _, h | .sgt a b, _, h
  | .lt a b, _, h | .slt a b, _, h | .le a b, _, h | .logicalAnd a b, _, h
  | .logicalOr a b, _, h | .ceilDiv a b, _, h | .wMulDown a b, _, h | .wDivUp a b, _, h
  | .min a b, _, h | .max a b, _, h | .mapping2 _ a b, _, h | .mapping2Word _ a b _, _, h
  | .structMember2 _ a b _, _, h => by
      dsimp only [encodeExpr?] at h
      cases ha : encodeExpr? a with
      | none => rw [ha] at h; cases h
      | some ta =>
          cases hb : encodeExpr? b with
          | none => rw [ha, hb] at h; cases h
          | some tb =>
              rw [ha, hb] at h; injection h with h; subst h
              dsimp only [decodeExpr]
              rw [decode_encodeExpr a ha, decode_encodeExpr b hb]
  | .mulDivDown a b c, _, h | .mulDivUp a b c, _, h | .ite a b c, _, h => by
      dsimp only [encodeExpr?] at h
      cases ha : encodeExpr? a with
      | none => rw [ha] at h; cases h
      | some ta =>
          cases hb : encodeExpr? b with
          | none => rw [ha, hb] at h; cases h
          | some tb =>
              cases hc : encodeExpr? c with
              | none => rw [ha, hb, hc] at h; cases h
              | some tc =>
                  rw [ha, hb, hc] at h; injection h with h; subst h
                  dsimp only [decodeExpr]
                  rw [decode_encodeExpr a ha, decode_encodeExpr b hb, decode_encodeExpr c hc]
  | .staticcall g t io is oo os, _, h | .delegatecall g t io is oo os, _, h => by
      dsimp only [encodeExpr?] at h
      cases hg : encodeExpr? g with
      | none => rw [hg] at h; cases h
      | some tg =>
          cases ht : encodeExpr? t with
          | none => rw [hg, ht] at h; cases h
          | some tt =>
              cases hio : encodeExpr? io with
              | none => rw [hg, ht, hio] at h; cases h
              | some tio =>
                  cases his : encodeExpr? is with
                  | none => rw [hg, ht, hio, his] at h; cases h
                  | some tis =>
                      cases hoo : encodeExpr? oo with
                      | none => rw [hg, ht, hio, his, hoo] at h; cases h
                      | some too =>
                          cases hos : encodeExpr? os with
                          | none => rw [hg, ht, hio, his, hoo, hos] at h; cases h
                          | some tos =>
                              rw [hg, ht, hio, his, hoo, hos] at h; injection h with h; subst h
                              dsimp only [decodeExpr]
                              rw [decode_encodeExpr g hg, decode_encodeExpr t ht,
                                decode_encodeExpr io hio, decode_encodeExpr is his,
                                decode_encodeExpr oo hoo, decode_encodeExpr os hos]
  | .call g t v io is oo os, _, h => by
      dsimp only [encodeExpr?] at h
      cases hg : encodeExpr? g with
      | none => rw [hg] at h; cases h
      | some tg =>
          cases ht : encodeExpr? t with
          | none => rw [hg, ht] at h; cases h
          | some tt =>
              cases hv : encodeExpr? v with
              | none => rw [hg, ht, hv] at h; cases h
              | some tv =>
                  cases hio : encodeExpr? io with
                  | none => rw [hg, ht, hv, hio] at h; cases h
                  | some tio =>
                      cases his : encodeExpr? is with
                      | none => rw [hg, ht, hv, hio, his] at h; cases h
                      | some tis =>
                          cases hoo : encodeExpr? oo with
                          | none => rw [hg, ht, hv, hio, his, hoo] at h; cases h
                          | some too =>
                              cases hos : encodeExpr? os with
                              | none => rw [hg, ht, hv, hio, his, hoo, hos] at h; cases h
                              | some tos =>
                                  rw [hg, ht, hv, hio, his, hoo, hos] at h; injection h with h; subst h
                                  dsimp only [decodeExpr]
                                  rw [decode_encodeExpr g hg, decode_encodeExpr t ht,
                                    decode_encodeExpr v hv, decode_encodeExpr io hio,
                                    decode_encodeExpr is his, decode_encodeExpr oo hoo,
                                    decode_encodeExpr os hos]
  | .mappingChain _ ks, _, h | .externalCall _ ks, _, h | .internalCall _ ks, _, h => by
      dsimp only [encodeExpr?] at h
      cases hks : encodeExprList? ks with
      | none => rw [hks] at h; cases h
      | some tks =>
          rw [hks] at h; injection h with h; subst h
          dsimp only [decodeExpr]
          rw [decode_encodeExprList ks hks]; rfl
  | .arrayElementWord _ _ _ _, _, h | .arrayElementDynamicWord _ _ _, _, h
  | .arrayElementDynamicDataOffset _ _, _, h | .paramDynamicHeadWord _ _, _, h
  | .paramDynamicMemberLength _ _, _, h | .paramDynamicMemberDataOffset _ _, _, h
  | .paramDynamicMemberElement _ _ _, _, h | .paramDynamicStaticComposite _ _, _, h
  | .abiLiteral _, _, h | .arrayElementDynamicMemberLength _ _ _, _, h
  | .arrayElementDynamicMemberDataOffset _ _ _, _, h
  | .arrayElementDynamicMemberElement _ _ _ _, _, h
  | .intrinsic _ _ _ _, _, h | .forkIfAtLeast _ _ _, _, h
  | .mulDiv512Down _ _ _, _, h | .mulDiv512Up _ _ _, _, h
  | .adtConstruct _ _ _, _, h | .adtTag _ _, _, h | .adtField _ _ _ _ _, _, h => by
      cases h

theorem decode_encodeExprList :
    ∀ (xs : List Expr) {t : RawTree}, encodeExprList? xs = some t → decodeExprList t = some xs
  | [], _, h => by injection h with h; subst h; rfl
  | x :: xr, _, h => by
      dsimp only [encodeExprList?] at h
      cases hx : encodeExpr? x with
      | none => rw [hx] at h; cases h
      | some tx =>
          cases hxr : encodeExprList? xr with
          | none => rw [hx, hxr] at h; cases h
          | some txr =>
              rw [hx, hxr] at h; injection h with h; subst h
              dsimp only [decodeExprList]
              rw [decode_encodeExpr x hx, decode_encodeExprList xr hxr]
end

/-- Total O(N) structural equality on Verity `Expr`s (`exprEq a b = true → a = b`). -/
def exprEq (a b : Expr) : Bool :=
  match encodeExpr? a, encodeExpr? b with
  | some ta, some tb => decide (ta = tb)
  | _, _ => false

def exprListEq (xs ys : List Expr) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => exprEq x y && exprListEq xr yr
  | _, _ => false

theorem exprEq_eq (a : Expr) {b : Expr} (h : exprEq a b = true) : a = b := by
  unfold exprEq at h
  cases ha : encodeExpr? a with
  | none => rw [ha] at h; cases h
  | some ta =>
      cases hb : encodeExpr? b with
      | none => rw [ha, hb] at h; cases h
      | some tb =>
          rw [ha, hb, decide_eq_true_eq] at h
          subst h
          have hda := decode_encodeExpr a ha
          have hdb := decode_encodeExpr b hb
          rw [hda] at hdb
          exact Option.some.inj hdb

theorem exprListEq_eq : ∀ (xs : List Expr) {ys : List Expr}, exprListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xr, y :: yr, h => by
      simp only [exprListEq, Bool.and_eq_true] at h
      rw [exprEq_eq x h.1, exprListEq_eq xr h.2]

mutual
def encodeStmt? : Stmt → Option RawTree
  | .revertEmpty => some (.leaf .d0 .d1 [] [])
  | .revertReturndata => some (.leaf .d0 .d2 [] [])
  | .stop => some (.leaf .d0 .d3 [] [])
  | .storageArrayPop f => some (.leaf .d0 .d4 [] [f])
  | .returnArray n => some (.leaf .d0 .d5 [] [n])
  | .returnBytes n => some (.leaf .d0 .d6 [] [n])
  | .returnStorageWords n => some (.leaf .d0 .d7 [] [n])
  | .panic .arithmeticOverflow => some (.leaf .d0 .d8 [] [])
  | .panic .divisionByZero => some (.leaf .d0 .d9 [] [])
  | .letVar n v => match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d0 [] [n]) tv) | none => none
  | .assignVar n v => match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d1 [] [n]) tv) | none => none
  | .setStorage f v => match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d2 [] [f]) tv) | none => none
  | .setStorageAddr f v => match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d3 [] [f]) tv) | none => none
  | .setImmutable n v => match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d4 [] [n]) tv) | none => none
  | .setStorageWord f o v =>
      match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d5 [o] [f]) tv) | none => none
  | .storageArrayPush f v =>
      match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d6 [] [f]) tv) | none => none
  | .require c m => match encodeExpr? c with | some tc => some (.pair (.leaf .d2 .d7 [] [m]) tc) | none => none
  | .panicCode c => match encodeExpr? c with | some tc => some (.pair (.leaf .d2 .d8 [] []) tc) | none => none
  | .return v => match encodeExpr? v with | some tv => some (.pair (.leaf .d2 .d9 [] []) tv) | none => none
  | .returnCodeData p => match encodeExpr? p with | some tp => some (.pair (.leaf .d3 .d0 [] []) tp) | none => none
  | .setStorageArrayElement f i v =>
      match encodeExpr? i, encodeExpr? v with
      | some ti, some tv => some (.pair (.leaf .d4 .d0 [] [f]) (.pair ti tv)) | _, _ => none
  | .setMapping f k v =>
      match encodeExpr? k, encodeExpr? v with
      | some tk, some tv => some (.pair (.leaf .d4 .d1 [] [f]) (.pair tk tv)) | _, _ => none
  | .setMappingWord f k o v =>
      match encodeExpr? k, encodeExpr? v with
      | some tk, some tv => some (.pair (.leaf .d4 .d2 [o] [f]) (.pair tk tv)) | _, _ => none
  | .setMappingPackedWord f k o p v =>
      match encodeExpr? k, encodeExpr? v with
      | some tk, some tv => some (.pair (.leaf .d4 .d3 [o, p.offset, p.width] [f]) (.pair tk tv))
      | _, _ => none
  | .setMappingUint f k v =>
      match encodeExpr? k, encodeExpr? v with
      | some tk, some tv => some (.pair (.leaf .d4 .d4 [] [f]) (.pair tk tv)) | _, _ => none
  | .setStructMember f k m v =>
      match encodeExpr? k, encodeExpr? v with
      | some tk, some tv => some (.pair (.leaf .d4 .d5 [] [f, m]) (.pair tk tv)) | _, _ => none
  | .mstore o v =>
      match encodeExpr? o, encodeExpr? v with
      | some to_, some tv => some (.pair (.leaf .d4 .d6 [] []) (.pair to_ tv)) | _, _ => none
  | .tstore o v =>
      match encodeExpr? o, encodeExpr? v with
      | some to_, some tv => some (.pair (.leaf .d4 .d7 [] []) (.pair to_ tv)) | _, _ => none
  | .revertMemory o z =>
      match encodeExpr? o, encodeExpr? z with
      | some to_, some tz => some (.pair (.leaf .d4 .d8 [] []) (.pair to_ tz)) | _, _ => none
  | .setMapping2 f a b v =>
      match encodeExpr? a, encodeExpr? b, encodeExpr? v with
      | some ta, some tb, some tv => some (.pair (.leaf .d5 .d0 [] [f]) (.pair ta (.pair tb tv)))
      | _, _, _ => none
  | .setMapping2Word f a b o v =>
      match encodeExpr? a, encodeExpr? b, encodeExpr? v with
      | some ta, some tb, some tv => some (.pair (.leaf .d5 .d1 [o] [f]) (.pair ta (.pair tb tv)))
      | _, _, _ => none
  | .setStructMember2 f a b m v =>
      match encodeExpr? a, encodeExpr? b, encodeExpr? v with
      | some ta, some tb, some tv => some (.pair (.leaf .d5 .d2 [] [f, m]) (.pair ta (.pair tb tv)))
      | _, _, _ => none
  | .calldatacopy d s z =>
      match encodeExpr? d, encodeExpr? s, encodeExpr? z with
      | some td, some ts, some tz => some (.pair (.leaf .d5 .d3 [] []) (.pair td (.pair ts tz)))
      | _, _, _ => none
  | .returndataCopy d s z =>
      match encodeExpr? d, encodeExpr? s, encodeExpr? z with
      | some td, some ts, some tz => some (.pair (.leaf .d5 .d4 [] []) (.pair td (.pair ts tz)))
      | _, _, _ => none
  | .returnValues vs =>
      match encodeExprList? vs with
      | some tvs => some (.pair (.leaf .d6 .d0 [] []) tvs) | none => none
  | .revertError e as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d6 .d1 [] [e]) tas) | none => none
  | .emit e as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d6 .d2 [] [e]) tas) | none => none
  | .internalCall f as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d6 .d3 [] [f]) tas) | none => none
  | .internalCallAssign ns f as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d6 .d4 [] (f :: ns)) tas) | none => none
  | .externalCallBind rs e as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d6 .d5 [] (e :: rs)) tas) | none => none
  | .tryExternalCallBind s rs e as_ =>
      match encodeExprList? as_ with
      | some tas => some (.pair (.leaf .d6 .d6 [] (s :: e :: rs)) tas) | none => none
  | .setMappingChain f ks v =>
      match encodeExprList? ks, encodeExpr? v with
      | some tks, some tv => some (.pair (.leaf .d6 .d7 [] [f]) (.pair tks tv)) | _, _ => none
  | .requireError c e as_ =>
      match encodeExpr? c, encodeExprList? as_ with
      | some tc, some tas => some (.pair (.leaf .d6 .d8 [] [e]) (.pair tc tas)) | _, _ => none
  | .rawLog ts o z =>
      match encodeExprList? ts, encodeExpr? o, encodeExpr? z with
      | some tts, some to_, some tz => some (.pair (.leaf .d6 .d9 [] []) (.pair tts (.pair to_ tz)))
      | _, _, _ => none
  | .ite c t e =>
      match encodeExpr? c, encodeStmtList? t, encodeStmtList? e with
      | some tc, some tt, some te => some (.pair (.leaf .d7 .d0 [] []) (.pair tc (.pair tt te)))
      | _, _, _ => none
  | .forEach v c b =>
      match encodeExpr? c, encodeStmtList? b with
      | some tc, some tb => some (.pair (.leaf .d7 .d1 [] [v]) (.pair tc tb)) | _, _ => none
  | .forEachSetBit v c b =>
      match encodeExpr? c, encodeStmtList? b with
      | some tc, some tb => some (.pair (.leaf .d7 .d2 [] [v]) (.pair tc tb)) | _, _ => none
  | .forEachWhile v c g b =>
      match encodeExpr? c, encodeExpr? g, encodeStmtList? b with
      | some tc, some tg, some tb => some (.pair (.leaf .d7 .d3 [] [v]) (.pair tc (.pair tg tb)))
      | _, _, _ => none
  | .unsafeBlock r b =>
      match encodeStmtList? b with
      | some tb => some (.pair (.leaf .d7 .d4 [] [r]) tb) | none => none
  | _ => none

def encodeStmtList? : List Stmt → Option RawTree
  | [] => some (.leaf .d0 .d0 [] [])
  | s :: sr =>
      match encodeStmt? s, encodeStmtList? sr with
      | some ts, some tsr => some (.pair ts tsr)
      | _, _ => none
end

mutual
def decodeStmt : RawTree → Option Stmt
  | .leaf .d0 .d1 [] [] => some .revertEmpty
  | .leaf .d0 .d2 [] [] => some .revertReturndata
  | .leaf .d0 .d3 [] [] => some .stop
  | .leaf .d0 .d4 [] [f] => some (.storageArrayPop f)
  | .leaf .d0 .d5 [] [n] => some (.returnArray n)
  | .leaf .d0 .d6 [] [n] => some (.returnBytes n)
  | .leaf .d0 .d7 [] [n] => some (.returnStorageWords n)
  | .leaf .d0 .d8 [] [] => some (.panic .arithmeticOverflow)
  | .leaf .d0 .d9 [] [] => some (.panic .divisionByZero)
  | .pair (.leaf .d2 .d0 [] [n]) tv => (decodeExpr tv).map (.letVar n)
  | .pair (.leaf .d2 .d1 [] [n]) tv => (decodeExpr tv).map (.assignVar n)
  | .pair (.leaf .d2 .d2 [] [f]) tv => (decodeExpr tv).map (.setStorage f)
  | .pair (.leaf .d2 .d3 [] [f]) tv => (decodeExpr tv).map (.setStorageAddr f)
  | .pair (.leaf .d2 .d4 [] [n]) tv => (decodeExpr tv).map (.setImmutable n)
  | .pair (.leaf .d2 .d5 [o] [f]) tv => (decodeExpr tv).map (.setStorageWord f o)
  | .pair (.leaf .d2 .d6 [] [f]) tv => (decodeExpr tv).map (.storageArrayPush f)
  | .pair (.leaf .d2 .d7 [] [m]) tc => (decodeExpr tc).map (fun c => .require c m)
  | .pair (.leaf .d2 .d8 [] []) tc => (decodeExpr tc).map .panicCode
  | .pair (.leaf .d2 .d9 [] []) tv => (decodeExpr tv).map .return
  | .pair (.leaf .d3 .d0 [] []) tp => (decodeExpr tp).map .returnCodeData
  | .pair (.leaf .d4 .d0 [] [f]) (.pair ti tv) =>
      match decodeExpr ti, decodeExpr tv with
      | some i, some v => some (.setStorageArrayElement f i v) | _, _ => none
  | .pair (.leaf .d4 .d1 [] [f]) (.pair tk tv) =>
      match decodeExpr tk, decodeExpr tv with
      | some k, some v => some (.setMapping f k v) | _, _ => none
  | .pair (.leaf .d4 .d2 [o] [f]) (.pair tk tv) =>
      match decodeExpr tk, decodeExpr tv with
      | some k, some v => some (.setMappingWord f k o v) | _, _ => none
  | .pair (.leaf .d4 .d3 [o, po, pw] [f]) (.pair tk tv) =>
      match decodeExpr tk, decodeExpr tv with
      | some k, some v => some (.setMappingPackedWord f k o { offset := po, width := pw } v)
      | _, _ => none
  | .pair (.leaf .d4 .d4 [] [f]) (.pair tk tv) =>
      match decodeExpr tk, decodeExpr tv with
      | some k, some v => some (.setMappingUint f k v) | _, _ => none
  | .pair (.leaf .d4 .d5 [] [f, m]) (.pair tk tv) =>
      match decodeExpr tk, decodeExpr tv with
      | some k, some v => some (.setStructMember f k m v) | _, _ => none
  | .pair (.leaf .d4 .d6 [] []) (.pair to_ tv) =>
      match decodeExpr to_, decodeExpr tv with | some o, some v => some (.mstore o v) | _, _ => none
  | .pair (.leaf .d4 .d7 [] []) (.pair to_ tv) =>
      match decodeExpr to_, decodeExpr tv with | some o, some v => some (.tstore o v) | _, _ => none
  | .pair (.leaf .d4 .d8 [] []) (.pair to_ tz) =>
      match decodeExpr to_, decodeExpr tz with | some o, some z => some (.revertMemory o z) | _, _ => none
  | .pair (.leaf .d5 .d0 [] [f]) (.pair ta (.pair tb tv)) =>
      match decodeExpr ta, decodeExpr tb, decodeExpr tv with
      | some a, some b, some v => some (.setMapping2 f a b v) | _, _, _ => none
  | .pair (.leaf .d5 .d1 [o] [f]) (.pair ta (.pair tb tv)) =>
      match decodeExpr ta, decodeExpr tb, decodeExpr tv with
      | some a, some b, some v => some (.setMapping2Word f a b o v) | _, _, _ => none
  | .pair (.leaf .d5 .d2 [] [f, m]) (.pair ta (.pair tb tv)) =>
      match decodeExpr ta, decodeExpr tb, decodeExpr tv with
      | some a, some b, some v => some (.setStructMember2 f a b m v) | _, _, _ => none
  | .pair (.leaf .d5 .d3 [] []) (.pair td (.pair ts tz)) =>
      match decodeExpr td, decodeExpr ts, decodeExpr tz with
      | some d, some s, some z => some (.calldatacopy d s z) | _, _, _ => none
  | .pair (.leaf .d5 .d4 [] []) (.pair td (.pair ts tz)) =>
      match decodeExpr td, decodeExpr ts, decodeExpr tz with
      | some d, some s, some z => some (.returndataCopy d s z) | _, _, _ => none
  | .pair (.leaf .d6 .d0 [] []) tvs => (decodeExprList tvs).map .returnValues
  | .pair (.leaf .d6 .d1 [] [e]) tas => (decodeExprList tas).map (.revertError e)
  | .pair (.leaf .d6 .d2 [] [e]) tas => (decodeExprList tas).map (.emit e)
  | .pair (.leaf .d6 .d3 [] [f]) tas => (decodeExprList tas).map (.internalCall f)
  | .pair (.leaf .d6 .d4 [] (f :: ns)) tas => (decodeExprList tas).map (.internalCallAssign ns f)
  | .pair (.leaf .d6 .d5 [] (e :: rs)) tas => (decodeExprList tas).map (.externalCallBind rs e)
  | .pair (.leaf .d6 .d6 [] (s :: e :: rs)) tas =>
      (decodeExprList tas).map (.tryExternalCallBind s rs e)
  | .pair (.leaf .d6 .d7 [] [f]) (.pair tks tv) =>
      match decodeExprList tks, decodeExpr tv with
      | some ks, some v => some (.setMappingChain f ks v) | _, _ => none
  | .pair (.leaf .d6 .d8 [] [e]) (.pair tc tas) =>
      match decodeExpr tc, decodeExprList tas with
      | some c, some as_ => some (.requireError c e as_) | _, _ => none
  | .pair (.leaf .d6 .d9 [] []) (.pair tts (.pair to_ tz)) =>
      match decodeExprList tts, decodeExpr to_, decodeExpr tz with
      | some ts, some o, some z => some (.rawLog ts o z) | _, _, _ => none
  | .pair (.leaf .d7 .d0 [] []) (.pair tc (.pair tt te)) =>
      match decodeExpr tc, decodeStmtList tt, decodeStmtList te with
      | some c, some t, some e => some (.ite c t e) | _, _, _ => none
  | .pair (.leaf .d7 .d1 [] [v]) (.pair tc tb) =>
      match decodeExpr tc, decodeStmtList tb with
      | some c, some b => some (.forEach v c b) | _, _ => none
  | .pair (.leaf .d7 .d2 [] [v]) (.pair tc tb) =>
      match decodeExpr tc, decodeStmtList tb with
      | some c, some b => some (.forEachSetBit v c b) | _, _ => none
  | .pair (.leaf .d7 .d3 [] [v]) (.pair tc (.pair tg tb)) =>
      match decodeExpr tc, decodeExpr tg, decodeStmtList tb with
      | some c, some g, some b => some (.forEachWhile v c g b) | _, _, _ => none
  | .pair (.leaf .d7 .d4 [] [r]) tb => (decodeStmtList tb).map (.unsafeBlock r)
  | _ => none

def decodeStmtList : RawTree → Option (List Stmt)
  | .leaf .d0 .d0 [] [] => some []
  | .pair ts tsr =>
      match decodeStmt ts, decodeStmtList tsr with
      | some s, some sr => some (s :: sr)
      | _, _ => none
  | _ => none
end

mutual
theorem decode_encodeStmt : ∀ (s : Stmt) {t : RawTree}, encodeStmt? s = some t → decodeStmt t = some s
  | .revertEmpty, _, h | .revertReturndata, _, h | .stop, _, h | .storageArrayPop _, _, h
  | .returnArray _, _, h | .returnBytes _, _, h | .returnStorageWords _, _, h => by
      injection h with h; subst h; rfl
  | .panic pc, _, h => by
      cases pc <;> (injection h with h; subst h; rfl)
  | .letVar _ v, _, h | .assignVar _ v, _, h | .setStorage _ v, _, h | .setStorageAddr _ v, _, h
  | .setImmutable _ v, _, h | .setStorageWord _ _ v, _, h | .storageArrayPush _ v, _, h
  | .require v _, _, h | .panicCode v, _, h | .return v, _, h | .returnCodeData v, _, h => by
      dsimp only [encodeStmt?] at h
      cases hv : encodeExpr? v with
      | none => rw [hv] at h; cases h
      | some tv =>
          rw [hv] at h; injection h with h; subst h
          dsimp only [decodeStmt]
          rw [decode_encodeExpr v hv]; rfl
  | .setStorageArrayElement _ a b, _, h | .setMapping _ a b, _, h | .setMappingWord _ a _ b, _, h
  | .setMappingUint _ a b, _, h | .setStructMember _ a _ b, _, h
  | .mstore a b, _, h | .tstore a b, _, h | .revertMemory a b, _, h => by
      dsimp only [encodeStmt?] at h
      cases ha : encodeExpr? a with
      | none => rw [ha] at h; cases h
      | some ta =>
          cases hb : encodeExpr? b with
          | none => rw [ha, hb] at h; cases h
          | some tb =>
              rw [ha, hb] at h; injection h with h; subst h
              dsimp only [decodeStmt]
              rw [decode_encodeExpr a ha, decode_encodeExpr b hb]
  | .setMappingPackedWord _ k _ p v, _, h => by
      cases p
      dsimp only [encodeStmt?] at h
      cases hk : encodeExpr? k with
      | none => rw [hk] at h; cases h
      | some tk =>
          cases hv : encodeExpr? v with
          | none => rw [hk, hv] at h; cases h
          | some tv =>
              rw [hk, hv] at h; injection h with h; subst h
              dsimp only [decodeStmt]
              rw [decode_encodeExpr k hk, decode_encodeExpr v hv]
  | .setMapping2 _ a b c, _, h | .setMapping2Word _ a b _ c, _, h
  | .setStructMember2 _ a b _ c, _, h | .calldatacopy a b c, _, h
  | .returndataCopy a b c, _, h => by
      dsimp only [encodeStmt?] at h
      cases ha : encodeExpr? a with
      | none => rw [ha] at h; cases h
      | some ta =>
          cases hb : encodeExpr? b with
          | none => rw [ha, hb] at h; cases h
          | some tb =>
              cases hc : encodeExpr? c with
              | none => rw [ha, hb, hc] at h; cases h
              | some tc =>
                  rw [ha, hb, hc] at h; injection h with h; subst h
                  dsimp only [decodeStmt]
                  rw [decode_encodeExpr a ha, decode_encodeExpr b hb, decode_encodeExpr c hc]
  | .returnValues as_, _, h | .revertError _ as_, _, h | .emit _ as_, _, h
  | .internalCall _ as_, _, h | .internalCallAssign _ _ as_, _, h
  | .externalCallBind _ _ as_, _, h | .tryExternalCallBind _ _ _ as_, _, h => by
      dsimp only [encodeStmt?] at h
      cases has : encodeExprList? as_ with
      | none => rw [has] at h; cases h
      | some tas =>
          rw [has] at h; injection h with h; subst h
          dsimp only [decodeStmt]
          rw [decode_encodeExprList as_ has]; rfl
  | .setMappingChain _ ks v, _, h => by
      dsimp only [encodeStmt?] at h
      cases hks : encodeExprList? ks with
      | none => rw [hks] at h; cases h
      | some tks =>
          cases hv : encodeExpr? v with
          | none => rw [hks, hv] at h; cases h
          | some tv =>
              rw [hks, hv] at h; injection h with h; subst h
              dsimp only [decodeStmt]
              rw [decode_encodeExprList ks hks, decode_encodeExpr v hv]
  | .requireError c _ as_, _, h => by
      dsimp only [encodeStmt?] at h
      cases hc : encodeExpr? c with
      | none => rw [hc] at h; cases h
      | some tc =>
          cases has : encodeExprList? as_ with
          | none => rw [hc, has] at h; cases h
          | some tas =>
              rw [hc, has] at h; injection h with h; subst h
              dsimp only [decodeStmt]
              rw [decode_encodeExpr c hc, decode_encodeExprList as_ has]
  | .rawLog ts o z, _, h => by
      dsimp only [encodeStmt?] at h
      cases hts : encodeExprList? ts with
      | none => rw [hts] at h; cases h
      | some tts =>
          cases ho : encodeExpr? o with
          | none => rw [hts, ho] at h; cases h
          | some to_ =>
              cases hz : encodeExpr? z with
              | none => rw [hts, ho, hz] at h; cases h
              | some tz =>
                  rw [hts, ho, hz] at h; injection h with h; subst h
                  dsimp only [decodeStmt]
                  rw [decode_encodeExprList ts hts, decode_encodeExpr o ho,
                    decode_encodeExpr z hz]
  | .ite c t e, _, h => by
      dsimp only [encodeStmt?] at h
      cases hc : encodeExpr? c with
      | none => rw [hc] at h; cases h
      | some tc =>
          cases ht : encodeStmtList? t with
          | none => rw [hc, ht] at h; cases h
          | some tt =>
              cases he : encodeStmtList? e with
              | none => rw [hc, ht, he] at h; cases h
              | some te =>
                  rw [hc, ht, he] at h; injection h with h; subst h
                  dsimp only [decodeStmt]
                  rw [decode_encodeExpr c hc, decode_encodeStmtList t ht,
                    decode_encodeStmtList e he]
  | .forEach _ c b, _, h | .forEachSetBit _ c b, _, h => by
      dsimp only [encodeStmt?] at h
      cases hc : encodeExpr? c with
      | none => rw [hc] at h; cases h
      | some tc =>
          cases hb : encodeStmtList? b with
          | none => rw [hc, hb] at h; cases h
          | some tb =>
              rw [hc, hb] at h; injection h with h; subst h
              dsimp only [decodeStmt]
              rw [decode_encodeExpr c hc, decode_encodeStmtList b hb]
  | .forEachWhile _ c g b, _, h => by
      dsimp only [encodeStmt?] at h
      cases hc : encodeExpr? c with
      | none => rw [hc] at h; cases h
      | some tc =>
          cases hg : encodeExpr? g with
          | none => rw [hc, hg] at h; cases h
          | some tg =>
              cases hb : encodeStmtList? b with
              | none => rw [hc, hg, hb] at h; cases h
              | some tb =>
                  rw [hc, hg, hb] at h; injection h with h; subst h
                  dsimp only [decodeStmt]
                  rw [decode_encodeExpr c hc, decode_encodeExpr g hg,
                    decode_encodeStmtList b hb]
  | .unsafeBlock _ b, _, h => by
      dsimp only [encodeStmt?] at h
      cases hb : encodeStmtList? b with
      | none => rw [hb] at h; cases h
      | some tb =>
          rw [hb] at h; injection h with h; subst h
          dsimp only [decodeStmt]
          rw [decode_encodeStmtList b hb]; rfl
  | .ecm _ _, _, h | .unsafeYul _, _, h | .matchAdt _ _ _, _, h => by
      cases h

theorem decode_encodeStmtList :
    ∀ (xs : List Stmt) {t : RawTree}, encodeStmtList? xs = some t → decodeStmtList t = some xs
  | [], _, h => by injection h with h; subst h; rfl
  | s :: sr, _, h => by
      dsimp only [encodeStmtList?] at h
      cases hs : encodeStmt? s with
      | none => rw [hs] at h; cases h
      | some ts =>
          cases hsr : encodeStmtList? sr with
          | none => rw [hs, hsr] at h; cases h
          | some tsr =>
              rw [hs, hsr] at h; injection h with h; subst h
              dsimp only [decodeStmtList]
              rw [decode_encodeStmt s hs, decode_encodeStmtList sr hsr]
end

/-- Total O(N) structural equality on Verity `Stmt`s (`stmtEq a b = true → a = b`). -/
def stmtEq (a b : Stmt) : Bool :=
  match encodeStmt? a, encodeStmt? b with
  | some ta, some tb => decide (ta = tb)
  | _, _ => false

def stmtListEq (xs ys : List Stmt) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => stmtEq x y && stmtListEq xr yr
  | _, _ => false

theorem stmtEq_eq (a : Stmt) {b : Stmt} (h : stmtEq a b = true) : a = b := by
  unfold stmtEq at h
  cases ha : encodeStmt? a with
  | none => rw [ha] at h; cases h
  | some ta =>
      cases hb : encodeStmt? b with
      | none => rw [ha, hb] at h; cases h
      | some tb =>
          rw [ha, hb, decide_eq_true_eq] at h
          subst h
          have hda := decode_encodeStmt a ha
          have hdb := decode_encodeStmt b hb
          rw [hda] at hdb
          exact Option.some.inj hdb

theorem stmtListEq_eq : ∀ (xs : List Stmt) {ys : List Stmt}, stmtListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xr, y :: yr, h => by
      simp only [stmtListEq, Bool.and_eq_true] at h
      rw [stmtEq_eq x h.1, stmtListEq_eq xr h.2]

/-! ## 3. Decidable Field, Type, Panic, and Expression Framing Predicates -/

def fieldTypeIsUint256 : FieldType → Bool
  | .uint256 => true
  | _ => false

/-- Decidable check for `StateBridge.HasRawStorageField`. -/
def hasRawStorageFieldBool (fields : List Field) (rawField : String) : Bool :=
  match findFieldWithResolvedSlot fields rawField with
  | some (field, _) =>
      fieldTypeIsUint256 field.ty && !field.isTransient && field.packedBits.isNone
  | none => false

theorem hasRawStorageFieldBool_sound {fields : List Field} {rawField : String}
    (h : hasRawStorageFieldBool fields rawField = true) :
    HasRawStorageField fields rawField := by
  unfold hasRawStorageFieldBool at h
  cases hFind : findFieldWithResolvedSlot fields rawField with
  | none => rw [hFind] at h; cases h
  | some fs =>
      rcases fs with ⟨field, slot⟩
      rw [hFind] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
      refine ⟨field, slot, hFind, ?_, h.1.2, h.2⟩
      have hTy := h.1.1
      cases hEq : field.ty <;> rw [hEq] at hTy <;> first | rfl | cases hTy

/-- Decidable check for `ControlFlow.ValidCustomError`. -/
def validCustomErrorBool (errors : List ErrorDef) (errName : String) (arity : Nat) : Bool :=
  match errors.filter (·.name == errName) with
  | [def_] => def_.params.length == arity && (def_.params.mapM Denote.customErrorScalarType).isSome
  | _ => false

theorem validCustomErrorBool_sound {errors : List ErrorDef} {errName : String} {arity : Nat}
    (h : validCustomErrorBool errors errName arity = true) :
    ValidCustomError errors errName arity := by
  unfold validCustomErrorBool at h
  cases hFilt : errors.filter (·.name == errName) with
  | nil => rw [hFilt] at h; cases h
  | cons def_ rest =>
      cases rest with
      | cons _ _ => rw [hFilt] at h; cases h
      | nil =>
          rw [hFilt] at h
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
          exact ⟨def_, hFilt, h.1, h.2⟩

/-- The SolAST table `sol` and the model table `mdl` declare the error `errName` identically:
    equal lists of definitions with that name. Checked at every custom-error use site, so only
    the errors a certified function references have to be in the model's table. -/
def errorTableAgreesAt (sol mdl : List ErrorDef) (errName : String) : Bool :=
  errorDefListEq (sol.filter (·.name == errName)) (mdl.filter (·.name == errName))

theorem errorTableAgreesAt_filter {sol mdl : List ErrorDef} {errName : String}
    (h : errorTableAgreesAt sol mdl errName = true) :
    sol.filter (·.name == errName) = mdl.filter (·.name == errName) :=
  errorDefListEq_eq h

theorem customErrorBytes_of_agreesAt (oracle : DenoteOracle) {sol mdl : List ErrorDef}
    {errName : String} (values : List Nat) (h : errorTableAgreesAt sol mdl errName = true) :
    Denote.customErrorBytes oracle sol errName values =
      Denote.customErrorBytes oracle mdl errName values :=
  Proofs.ControlFlow.customErrorBytes_congr_filter oracle values (errorTableAgreesAt_filter h)

/-- Decidable check for `NarrowArith.IsPanicStmt code s`. -/
def isPanicStmtBool (code : Nat) (s : Stmt) : Bool :=
  (code == 0x11 && stmtEq s (.panic .arithmeticOverflow)) ||
  (code == 0x12 && stmtEq s (.panic .divisionByZero)) ||
  (decide (code < 2 ^ 256) && stmtEq s (.panicCode (.literal code)))

theorem isPanicStmtBool_sound {code : Nat} {s : Stmt}
    (h : isPanicStmtBool code s = true) :
    IsPanicStmt code s := by
  unfold isPanicStmtBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (⟨rfl, hEq⟩ | ⟨rfl, hEq⟩) | ⟨hLt, hEq⟩
  · rw [stmtEq_eq s hEq]; exact NarrowArith.isPanicStmt_arithmeticOverflow
  · rw [stmtEq_eq s hEq]; exact NarrowArith.isPanicStmt_divisionByZero
  · rw [stmtEq_eq s hEq]; exact NarrowArith.isPanicStmt_panicCode hLt

/-- True iff `ty.clean w = w` holds for ALL `w : Word`. -/
def tyIsIdentityClean : SolType → Bool
  | .uintN bits => decide (256 ≤ bits)
  | .intN bits => bits == 256
  | .bytesN n => n == 32
  | .enumTy _ | .storagePtr _ | .opaqueDynamic _ => true
  | .udvt _ u => tyIsIdentityClean u
  | .address | .bool => false

theorem tyIsIdentityClean_sound {ty : SolType} (h : tyIsIdentityClean ty = true) (w : Word) :
    ty.clean w = w := by
  induction ty with
  | uintN bits =>
      simp only [tyIsIdentityClean, decide_eq_true_eq] at h
      simp [SolType.clean, h]
  | intN bits =>
      simp only [tyIsIdentityClean, beq_iff_eq] at h
      subst h; simp
  | bytesN n =>
      simp only [tyIsIdentityClean, beq_iff_eq] at h
      subst h; simp
  | enumTy _ | storagePtr _ | opaqueDynamic _ => rfl
  | udvt _ _ ih => exact ih h
  | address | bool => cases h

/-- Syntactic check that `evalExprOne ... sExpr = .ok w _` always yields `ty.clean w = w`. -/
def solExprAlwaysCleanFor (ty : SolType) (e : SolExpr) : Bool :=
  if tyIsIdentityClean ty then
    true
  else
    match e with
    | .lit _ eTy | .var _ eTy | .immutable _ eTy
    | .storageRead _ _ eTy | .cast _ eTy _ => eTy.base == ty.base
    | .unOp .neg eTy _ _ | .unOp .bitNot eTy _ _ => eTy.base == ty.base
    | .unOp .logNot _ _ _ => ty.base == .bool
    | .binOp op eTy _ _ _ =>
        match op with
        | .eq | .neq | .lt | .le | .gt | .ge | .logAnd | .logOr => ty.base == .bool
        | _ => eTy.base == ty.base
    | _ => false

/-- Check that `cand` evaluates to `(ty.clean w).val` whenever `vRaw` evaluates to `w.val`
    on the result `w` of `sExpr`. -/
def matchCleanedExpr (ty : SolType) (sExpr : SolExpr) (vRaw cand : Expr) : Bool :=
  (solExprAlwaysCleanFor ty sExpr && exprEq cand vRaw) ||
  exprEq cand (cleanVerityExpr ty vRaw)

/-- Syntactic check that `e : SolExpr` never mutates `SolState` (no `internalCall` or `assumedExpr`). -/
def solExprStatePreserving : SolExpr → Bool
  | .lit _ _ | .var _ _ | .immutable _ _ | .env _
  | .erc7201Root _ _ | .topSlot _ _ => true
  | .mapIndex b k _ _ => solExprStatePreserving b && solExprStatePreserving k
  | .structFieldSlot b _ _ => solExprStatePreserving b
  | .storageRead s _ _ => solExprStatePreserving s
  | .unOp _ _ _ a => solExprStatePreserving a
  | .binOp _ _ _ l r => solExprStatePreserving l && solExprStatePreserving r
  | .cast _ _ a => solExprStatePreserving a
  | .cond c t f =>
      solExprStatePreserving c && solExprStatePreserving t && solExprStatePreserving f
  | .internalCall _ _ _ | .assumedExpr _ _ _ => false

/-- Syntactic check that a Verity `Expr` is total (`Denote.evalExpr ... e = some _`)
    in every `DenoteState`. -/
def exprAlwaysEvaluates : Expr → Bool
  | .literal _ | .param _ | .localVar _ | .immutable _
  | .caller | .contractAddress | .txOrigin | .chainid | .msgValue
  | .selfBalance | .blockTimestamp | .blockNumber | .blobbasefee
  | .baseFee | .gasPrice | .calldatasize | .returndataSize => true
  | .mload a | .tload a | .calldataload a | .extcodesize a
  | .bitNot a | .logicalNot a => exprAlwaysEvaluates a
  | .keccak256 a b | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b
  | .mod a b | .smod a b | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .ge a b | .gt a b | .sgt a b | .lt a b | .slt a b | .le a b
  | .logicalAnd a b | .logicalOr a b | .min a b | .max a b
  | .ceilDiv a b | .wMulDown a b | .wDivUp a b =>
      exprAlwaysEvaluates a && exprAlwaysEvaluates b
  | .ite a b c | .mulDivDown a b c | .mulDivUp a b c =>
      exprAlwaysEvaluates a && exprAlwaysEvaluates b && exprAlwaysEvaluates c
  | .externalCall name [a, b] =>
      name == builtinExpName && exprAlwaysEvaluates a && exprAlwaysEvaluates b
  | _ => false

/-- Syntactic check that a Verity `Expr` depends ONLY on literals, immutables,
    immutable transaction/block env fields, and local bindings outside `writtenVars`. -/
def exprOnlyEnvAndUnwrittenLocals (writtenVars : List String) : Expr → Bool
  | .literal _ | .immutable _
  | .caller | .contractAddress | .txOrigin | .chainid | .msgValue
  | .blockTimestamp | .blockNumber | .baseFee | .gasPrice => true
  | .localVar name | .param name => !(writtenVars.contains name)
  | .bitNot a | .logicalNot a => exprOnlyEnvAndUnwrittenLocals writtenVars a
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b
  | .mod a b | .smod a b | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .ge a b | .gt a b | .sgt a b | .lt a b | .slt a b | .le a b
  | .logicalAnd a b | .logicalOr a b | .min a b | .max a b
  | .ceilDiv a b | .wMulDown a b | .wDivUp a b =>
      exprOnlyEnvAndUnwrittenLocals writtenVars a &&
      exprOnlyEnvAndUnwrittenLocals writtenVars b
  | .ite a b c | .mulDivDown a b c | .mulDivUp a b c =>
      exprOnlyEnvAndUnwrittenLocals writtenVars a &&
      exprOnlyEnvAndUnwrittenLocals writtenVars b &&
      exprOnlyEnvAndUnwrittenLocals writtenVars c
  | .externalCall name [a, b] =>
      name == builtinExpName &&
      exprOnlyEnvAndUnwrittenLocals writtenVars a &&
      exprOnlyEnvAndUnwrittenLocals writtenVars b
  | _ => false

/-- True when `Denote.evalExpr ... vExpr` is guaranteed invariant across `Denote.execStmtList ... stmts = .continue _`. -/
def exprPreservedAcrossStmts (stmts : List Stmt) (vExpr : Expr) : Bool :=
  stmts.isEmpty || exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars stmts) vExpr

/-- Decidable check for `ControlFlow.TupleTargetsAligned`. -/
def tupleTargetsAlignedBool (lmap : LocalBindings) :
    List (Option String) → List (Option String) → Bool
  | [], [] => true
  | none :: ss, none :: vs => tupleTargetsAlignedBool lmap ss vs
  | some s :: ss, some v :: vs =>
      lmap.lookup s == some v && tupleTargetsAlignedBool lmap ss vs
  | _, _ => false

theorem tupleTargetsAlignedBool_sound {lmap : LocalBindings} :
    ∀ {ss vs : List (Option String)},
      tupleTargetsAlignedBool lmap ss vs = true →
      TupleTargetsAligned lmap.toLocalMap ss vs
  | [], [], _ => .nil
  | none :: ss, none :: vs, h =>
      .cons_none (tupleTargetsAlignedBool_sound h)
  | some s :: ss, some v :: vs, h => by
      simp only [tupleTargetsAlignedBool, Bool.and_eq_true, beq_iff_eq] at h
      exact .cons_some h.1 (tupleTargetsAlignedBool_sound h.2)

/-! ## 4. Non-Recursive Pattern Checkers for Individual Lowering Rules -/

def extractStorageReadSlot? (rawField : String) (ty : SolType) (cleaned : Bool) (vExpr : Expr) :
    Option Expr :=
  if !cleaned then
    if tyIsIdentityClean ty then
      match vExpr with
      | .storageArrayElement rf vSlot => if rf == rawField then some vSlot else none
      | _ => none
    else
      none
  else
    match ty.base with
    | .uintN bits =>
        if 256 ≤ bits then
          match vExpr with
          | .storageArrayElement rf vSlot => if rf == rawField then some vSlot else none
          | _ => none
        else
          match vExpr with
          | .bitAnd (.storageArrayElement rf vSlot) mask =>
              if rf == rawField && exprEq mask (.literal (2 ^ bits - 1)) then some vSlot else none
          | _ => none
    | .intN bits =>
        if 0 < bits ∧ bits < 256 then
          match vExpr with
          | .signextend idx (.storageArrayElement rf vSlot) =>
              if rf == rawField && exprEq idx (.literal (bits / 8 - 1)) then some vSlot else none
          | _ => none
        else
          match vExpr with
          | .storageArrayElement rf vSlot => if rf == rawField then some vSlot else none
          | _ => none
    | .address =>
        match vExpr with
        | .bitAnd (.storageArrayElement rf vSlot) mask =>
            if rf == rawField && exprEq mask (.literal (2 ^ 160 - 1)) then some vSlot else none
        | _ => none
    | .bool =>
        match vExpr with
        | .logicalNot (.logicalNot (.storageArrayElement rf vSlot)) =>
            if rf == rawField then some vSlot else none
        | _ => none
    | .bytesN n =>
        if n == 32 then
          match vExpr with
          | .storageArrayElement rf vSlot => if rf == rawField then some vSlot else none
          | _ => none
        else
          match vExpr with
          | .bitAnd (.storageArrayElement rf vSlot) mask =>
              if rf == rawField &&
                  exprEq mask (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n)))) then
                some vSlot
              else
                none
          | _ => none
    | .enumTy _ | .udvt _ _ | .storagePtr _ | .opaqueDynamic _ =>
        match vExpr with
        | .storageArrayElement rf vSlot => if rf == rawField then some vSlot else none
        | _ => none

def extractPackedReadSlot? (rawField : String) (pb : PackedBits) (ty : SolType)
    (offsetZeroSimplified : Bool) (vExpr : Expr) : Option Expr :=
  if !(Denote.packedBitsValid pb) then
    none
  else if offsetZeroSimplified && pb.offset != 0 then
    none
  else
    let matchCore : Expr → Option Expr := fun core =>
      if offsetZeroSimplified then
        match core with
        | .storageArrayElement rf vSlot => if rf == rawField then some vSlot else none
        | _ => none
      else
        match core with
        | .shr off (.storageArrayElement rf vSlot) =>
            if rf == rawField && exprEq off (.literal pb.offset) then some vSlot else none
        | _ => none
    match ty.base with
    | .uintN bits =>
        if pb.width == bits && decide (bits < 256) then
          match vExpr with
          | .bitAnd core mask =>
              if exprEq mask (.literal (2 ^ bits - 1)) then matchCore core else none
          | _ => none
        else
          none
    | .address =>
        if pb.width == 160 then
          match vExpr with
          | .bitAnd core mask =>
              if exprEq mask (.literal (2 ^ 160 - 1)) then matchCore core else none
          | _ => none
        else
          none
    | .bool =>
        if decide (pb.width < 256) then
          match vExpr with
          | .logicalNot (.logicalNot (.bitAnd core mask)) =>
              if exprEq mask (.literal (2 ^ pb.width - 1)) then matchCore core else none
          | _ => none
        else
          none
    | .intN bits =>
        if pb.width == bits && decide (0 < bits ∧ bits < 256) then
          match vExpr with
          | .signextend idx (.bitAnd core mask) =>
              if exprEq idx (.literal (bits / 8 - 1)) && exprEq mask (.literal (2 ^ bits - 1)) then
                matchCore core
              else
                none
          | _ => none
        else
          none
    | _ => none

def checkPureBinOpShape (op : SolBinOp) (ty : SolType) (effChecked : Bool)
    (sA sB : SolExpr) (vA vB vOut : Expr) : Bool :=
  match op with
  | .add =>
      !effChecked &&
      match ty.base with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitAnd (.add eA eB) mask =>
              decide (bits < 256) && exprEq mask (.literal (2 ^ bits - 1)) &&
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | .add eA eB =>
              bits == 256 &&
              matchCleanedExpr (.uintN 256) sA vA eA &&
              matchCleanedExpr (.uintN 256) sB vB eB
          | _ => false
      | .intN bits =>
          decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
          match vOut with
          | .signextend idx (.add eA eB) =>
              decide (bits < 256) && exprEq idx (.literal (bits / 8 - 1)) &&
              matchCleanedExpr (.intN bits) sA vA eA &&
              matchCleanedExpr (.intN bits) sB vB eB
          | .add eA eB =>
              bits == 256 &&
              matchCleanedExpr (.intN 256) sA vA eA &&
              matchCleanedExpr (.intN 256) sB vB eB
          | _ => false
      | _ => false
  | .sub =>
      !effChecked &&
      match ty.base with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitAnd (.sub eA eB) mask =>
              decide (bits < 256) && exprEq mask (.literal (2 ^ bits - 1)) &&
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | .sub eA eB =>
              bits == 256 &&
              matchCleanedExpr (.uintN 256) sA vA eA &&
              matchCleanedExpr (.uintN 256) sB vB eB
          | _ => false
      | .intN bits =>
          decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
          match vOut with
          | .signextend idx (.sub eA eB) =>
              decide (bits < 256) && exprEq idx (.literal (bits / 8 - 1)) &&
              matchCleanedExpr (.intN bits) sA vA eA &&
              matchCleanedExpr (.intN bits) sB vB eB
          | .sub eA eB =>
              bits == 256 &&
              matchCleanedExpr (.intN 256) sA vA eA &&
              matchCleanedExpr (.intN 256) sB vB eB
          | _ => false
      | _ => false
  | .mul =>
      !effChecked &&
      match ty.base with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitAnd (.mul eA eB) mask =>
              decide (bits < 256) && exprEq mask (.literal (2 ^ bits - 1)) &&
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | .mul eA eB =>
              bits == 256 &&
              matchCleanedExpr (.uintN 256) sA vA eA &&
              matchCleanedExpr (.uintN 256) sB vB eB
          | _ => false
      | .intN bits =>
          decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
          match vOut with
          | .signextend idx (.mul eA eB) =>
              decide (bits < 256) && exprEq idx (.literal (bits / 8 - 1)) &&
              matchCleanedExpr (.intN bits) sA vA eA &&
              matchCleanedExpr (.intN bits) sB vB eB
          | .mul eA eB =>
              bits == 256 &&
              matchCleanedExpr (.intN 256) sA vA eA &&
              matchCleanedExpr (.intN 256) sB vB eB
          | _ => false
      | _ => false
  | .exp =>
      !effChecked &&
      match ty.base with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitAnd (.externalCall fn [eBase, eExp]) mask =>
              fn == builtinExpName && decide (bits < 256) &&
              exprEq mask (.literal (2 ^ bits - 1)) &&
              matchCleanedExpr (.uintN bits) sA vA eBase && exprEq eExp vB
          | .externalCall fn [eBase, eExp] =>
              fn == builtinExpName && bits == 256 &&
              matchCleanedExpr (.uintN 256) sA vA eBase && exprEq eExp vB
          | _ => false
      | _ => false
  | .bitAnd =>
      match ty with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitAnd eA eB =>
              (matchCleanedExpr (.uintN bits) sA vA eA &&
               matchCleanedExpr (.uintN bits) sB vB eB) ||
              (match vOut with
               | .bitAnd (.bitAnd eA' eB') mask =>
                   decide (bits < 256) && exprEq mask (.literal (2 ^ bits - 1)) &&
                   matchCleanedExpr (.uintN bits) sA vA eA' &&
                   matchCleanedExpr (.uintN bits) sB vB eB'
               | _ => false)
          | _ => false
      | _ =>
          exprEq vOut (cleanVerityExpr ty (.bitAnd vA vB)) &&
          solExprAlwaysCleanFor ty sA && solExprAlwaysCleanFor ty sB
  | .bitOr =>
      match ty with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitOr eA eB =>
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | .bitAnd (.bitOr eA eB) mask =>
              decide (bits < 256) && exprEq mask (.literal (2 ^ bits - 1)) &&
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | _ => false
      | _ =>
          exprEq vOut (cleanVerityExpr ty (.bitOr vA vB)) &&
          solExprAlwaysCleanFor ty sA && solExprAlwaysCleanFor ty sB
  | .bitXor =>
      match ty with
      | .uintN bits =>
          decide (0 < bits ∧ bits ≤ 256) &&
          match vOut with
          | .bitXor eA eB =>
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | .bitAnd (.bitXor eA eB) mask =>
              decide (bits < 256) && exprEq mask (.literal (2 ^ bits - 1)) &&
              matchCleanedExpr (.uintN bits) sA vA eA &&
              matchCleanedExpr (.uintN bits) sB vB eB
          | _ => false
      | _ =>
          exprEq vOut (cleanVerityExpr ty (.bitXor vA vB)) &&
          solExprAlwaysCleanFor ty sA && solExprAlwaysCleanFor ty sB
  | .shl =>
      (exprEq vOut (cleanVerityExpr ty (.shl vB vA)) && solExprAlwaysCleanFor ty sA) ||
      exprEq vOut (cleanVerityExpr ty (.shl vB (cleanVerityExpr ty vA)))
  | .shr =>
      if ty.isSigned then
        match ty with
        | .intN bits =>
            decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
            match vOut with
            | .sar eShift eVal =>
                exprEq eShift vB && matchCleanedExpr (.intN bits) sA vA eVal
            | _ => false
        | _ => false
      else
        match ty with
        | .uintN bits =>
            decide (0 < bits ∧ bits ≤ 256) &&
            match vOut with
            | .shr eShift eVal =>
                exprEq eShift vB && matchCleanedExpr (.uintN bits) sA vA eVal
            | _ => false
        | _ =>
            (exprEq vOut (cleanVerityExpr ty (.shr vB vA)) && solExprAlwaysCleanFor ty sA) ||
            exprEq vOut (cleanVerityExpr ty (.shr vB (cleanVerityExpr ty vA)))
  | .eq =>
      match vOut with
      | .eq eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
      | _ => false
  | .neq =>
      match vOut with
      | .logicalNot (.eq eA eB) => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
      | _ => false
  | .lt =>
      if ty.isSigned then
        match vOut with
        | .slt eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
      else
        match vOut with
        | .lt eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
  | .gt =>
      if ty.isSigned then
        match vOut with
        | .sgt eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
      else
        match vOut with
        | .gt eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
  | .le =>
      if ty.isSigned then
        match vOut with
        | .logicalNot (.sgt eA eB) => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
      else
        match vOut with
        | .le eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
  | .ge =>
      if ty.isSigned then
        match vOut with
        | .logicalNot (.slt eA eB) => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
      else
        match vOut with
        | .ge eA eB => matchCleanedExpr ty sA vA eA && matchCleanedExpr ty sB vB eB
        | _ => false
  | .div | .mod | .logAnd | .logOr => false

def checkCheckedBinOpGuard (op : SolBinOp) (ty : SolType) (checked : Bool) (inUnchecked : Bool)
    (destTmp : String) (sA sB : SolExpr) (vA vB : Expr) (guardStmt : Stmt) : Bool :=
  match op, ty with
  | .add, .uintN 256 =>
      checked && !inUnchecked &&
      match guardStmt with
      | .ite (.lt (.add eA1 eB1) eA2) [pStmt] [.assignVar dst (.add eA3 eB2)] =>
          dst == destTmp && isPanicStmtBool 0x11 pStmt &&
          exprEq eA1 vA && exprEq eA2 vA && exprEq eA3 vA &&
          exprEq eB1 vB && exprEq eB2 vB
      | _ => false
  | .add, .uintN bits =>
      checked && !inUnchecked && decide (0 < bits ∧ bits < 256) &&
      match guardStmt with
      | .ite (.lt lim (.add eA1 eB1)) [pStmt] [.assignVar dst (.add eA2 eB2)] =>
          dst == destTmp && isPanicStmtBool 0x11 pStmt &&
          exprEq lim (.literal (2 ^ bits - 1)) &&
          exprEq eA1 eA2 && exprEq eB1 eB2 &&
          matchCleanedExpr (.uintN bits) sA vA eA1 &&
          matchCleanedExpr (.uintN bits) sB vB eB1
      | _ => false
  | .sub, .uintN bits =>
      checked && !inUnchecked && decide (0 < bits ∧ bits ≤ 256) &&
      match guardStmt with
      | .ite (.lt eA1 eB1) [pStmt] [.assignVar dst (.sub eA2 eB2)] =>
          dst == destTmp && isPanicStmtBool 0x11 pStmt &&
          exprEq eA1 eA2 && exprEq eB1 eB2 &&
          matchCleanedExpr (.uintN bits) sA vA eA1 &&
          matchCleanedExpr (.uintN bits) sB vB eB1
      | _ => false
  | .mul, .uintN 256 =>
      checked && !inUnchecked &&
      match guardStmt with
      | .ite (.eq eA1 z) [.assignVar dst1 (.mul eA2 eB1)]
          [.ite (.eq (.div (.mul eA3 eB2) eA4) eB3) [.assignVar dst2 (.mul eA5 eB4)] [pStmt]] =>
          dst1 == destTmp && dst2 == destTmp && isPanicStmtBool 0x11 pStmt &&
          exprEq z (.literal 0) &&
          exprEq eA1 vA && exprEq eA2 vA && exprEq eA3 vA && exprEq eA4 vA && exprEq eA5 vA &&
          exprEq eB1 vB && exprEq eB2 vB && exprEq eB3 vB && exprEq eB4 vB
      | _ => false
  | .mul, .uintN bits =>
      checked && !inUnchecked && decide (0 < bits ∧ bits < 256) &&
      match guardStmt with
      | .ite (.eq eA1 z) [b1] [.ite (.eq (.div (.mul eA2 eB1) eA3) eB2) [b2] [pStmt]] =>
          isPanicStmtBool 0x11 pStmt && exprEq z (.literal 0) &&
          stmtEq b1 b2 &&
          exprEq eA1 eA2 && exprEq eA1 eA3 && exprEq eB1 eB2 &&
          matchCleanedExpr (.uintN bits) sA vA eA1 &&
          matchCleanedExpr (.uintN bits) sB vB eB1 &&
          (match b1 with
           | .ite (.lt lim (.mul eA4 eB3)) [pStmt2] [.assignVar dst (.mul eA5 eB4)] =>
               dst == destTmp && isPanicStmtBool 0x11 pStmt2 &&
               exprEq lim (.literal (2 ^ bits - 1)) &&
               exprEq eA4 eA1 && exprEq eA5 eA1 && exprEq eB3 eB1 && exprEq eB4 eB1
           | _ => false)
      | _ => false
  | .div, .uintN bits =>
      decide (0 < bits ∧ bits ≤ 256) &&
      match guardStmt with
      | .ite (.eq eB1 z) [pStmt] [.assignVar dst (.div eA1 eB2)] =>
          dst == destTmp && isPanicStmtBool 0x12 pStmt &&
          exprEq z (.literal 0) && exprEq eB1 eB2 &&
          matchCleanedExpr (.uintN bits) sA vA eA1 &&
          matchCleanedExpr (.uintN bits) sB vB eB1
      | _ => false
  | .mod, .uintN bits =>
      decide (0 < bits ∧ bits ≤ 256) &&
      match guardStmt with
      | .ite (.eq eB1 z) [pStmt] [.assignVar dst (.mod eA1 eB2)] =>
          dst == destTmp && isPanicStmtBool 0x12 pStmt &&
          exprEq z (.literal 0) && exprEq eB1 eB2 &&
          matchCleanedExpr (.uintN bits) sA vA eA1 &&
          matchCleanedExpr (.uintN bits) sB vB eB1
      | _ => false
  | .div, .intN bits =>
      checked && !inUnchecked && decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
      match guardStmt with
      | .ite (.eq eB1 z) [divP]
          [.ite (.eq eA1 minLit)
            [.ite (.eq eB2 negOneLit) [ovP] [.assignVar dst1 (.sdiv eA2 eB3)]]
            [.assignVar dst2 (.sdiv eA3 eB4)]] =>
          dst1 == destTmp && dst2 == destTmp &&
          isPanicStmtBool 0x12 divP && isPanicStmtBool 0x11 ovP &&
          exprEq z (.literal 0) &&
          exprEq minLit (.literal (2 ^ 256 - 2 ^ (bits - 1))) &&
          exprEq negOneLit (.literal (2 ^ 256 - 1)) &&
          exprEq eA1 eA2 && exprEq eA1 eA3 &&
          exprEq eB1 eB2 && exprEq eB1 eB3 && exprEq eB1 eB4 &&
          matchCleanedExpr (.intN bits) sA vA eA1 &&
          matchCleanedExpr (.intN bits) sB vB eB1
      | _ => false
  | .mod, .intN bits =>
      decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
      match guardStmt with
      | .ite (.eq eB1 z) [divP] [.assignVar dst (.smod eA1 eB2)] =>
          dst == destTmp && isPanicStmtBool 0x12 divP &&
          exprEq z (.literal 0) && exprEq eB1 eB2 &&
          matchCleanedExpr (.intN bits) sA vA eA1 &&
          matchCleanedExpr (.intN bits) sB vB eB1
      | _ => false
  | _, _ => false

def checkCheckedSignedNarrowTail (op : SolBinOp) (ty : SolType) (checked : Bool)
    (inUnchecked : Bool) (lmap : LocalBindings) (auxVar destTmp : String)
    (sA sB : SolExpr) (vA vB : Expr) (tailStmts : List Stmt) : Bool :=
  checked && !inUnchecked && auxVar != destTmp &&
  lmap.disjointTarget auxVar && lmap.disjointTarget destTmp &&
  match ty with
  | .intN bits =>
      decide (0 < bits ∧ bits < 256) && (bits % 8 == 0) &&
      match op, tailStmts with
      | .add, [.letVar sv (.add eA eB), .letVar dv z,
               .ite (.eq (.localVar sv1) (.signextend idx (.localVar sv2)))
                 [.assignVar dv2 (.localVar sv3)] [pStmt]] =>
          sv == auxVar && sv1 == auxVar && sv2 == auxVar && sv3 == auxVar &&
          dv == destTmp && dv2 == destTmp &&
          exprEq z (.literal 0) && exprEq idx (.literal (bits / 8 - 1)) &&
          isPanicStmtBool 0x11 pStmt &&
          matchCleanedExpr (.intN bits) sA vA eA &&
          matchCleanedExpr (.intN bits) sB vB eB
      | .sub, [.letVar sv (.sub eA eB), .letVar dv z,
               .ite (.eq (.localVar sv1) (.signextend idx (.localVar sv2)))
                 [.assignVar dv2 (.localVar sv3)] [pStmt]] =>
          sv == auxVar && sv1 == auxVar && sv2 == auxVar && sv3 == auxVar &&
          dv == destTmp && dv2 == destTmp &&
          exprEq z (.literal 0) && exprEq idx (.literal (bits / 8 - 1)) &&
          isPanicStmtBool 0x11 pStmt &&
          matchCleanedExpr (.intN bits) sA vA eA &&
          matchCleanedExpr (.intN bits) sB vB eB
      | _, _ => false
  | _ => false

def checkScalarCastShape (fromTy toTy : SolType) (sArg : SolExpr) (vArg vOut : Expr) : Bool :=
  if IsDirectCleanCast fromTy toTy then
    (exprEq vOut (cleanVerityExpr toTy vArg) && solExprAlwaysCleanFor fromTy sArg) ||
    exprEq vOut (cleanVerityExpr toTy (cleanVerityExpr fromTy vArg))
  else
    match fromTy, toTy with
    | .bytesN n, .uintN bits =>
        decide (n ≤ 32) &&
        ((exprEq vOut (cleanVerityExpr (.uintN bits) (.shr (.literal (8 * (32 - n))) vArg)) &&
          solExprAlwaysCleanFor (.bytesN n) sArg) ||
         exprEq vOut (cleanVerityExpr (.uintN bits)
           (.shr (.literal (8 * (32 - n))) (cleanVerityExpr (.bytesN n) vArg))))
    | .bytesN n, .address =>
        decide (n ≤ 32) &&
        ((exprEq vOut (.bitAnd (.shr (.literal (8 * (32 - n))) vArg) (.literal (2 ^ 160 - 1))) &&
          solExprAlwaysCleanFor (.bytesN n) sArg) ||
         exprEq vOut (.bitAnd (.shr (.literal (8 * (32 - n))) (cleanVerityExpr (.bytesN n) vArg))
           (.literal (2 ^ 160 - 1))))
    | .uintN bits, .bytesN n =>
        decide (n ≤ 32) &&
        ((exprEq vOut (cleanVerityExpr (.bytesN n) (.shl (.literal (8 * (32 - n))) vArg)) &&
          solExprAlwaysCleanFor (.uintN bits) sArg) ||
         exprEq vOut (cleanVerityExpr (.bytesN n)
           (.shl (.literal (8 * (32 - n))) (cleanVerityExpr (.uintN bits) vArg))))
    | .address, .bytesN n =>
        decide (n ≤ 32) &&
        ((exprEq vOut (cleanVerityExpr (.bytesN n) (.shl (.literal (8 * (32 - n))) vArg)) &&
          solExprAlwaysCleanFor .address sArg) ||
         exprEq vOut (cleanVerityExpr (.bytesN n)
           (.shl (.literal (8 * (32 - n))) (cleanVerityExpr .address vArg))))
    | _, _ => false

/-- Every value cleaned at `ty` fits in `width` bits (no mask needed before splicing). -/
def cleanFitsWidth (ty : SolType) (width : Nat) : Bool :=
  match ty with
  | .bool => decide (1 ≤ width)
  | .uintN n => decide (0 < n) && decide (n ≤ 256) && decide (n ≤ width)
  | .address => decide (160 ≤ width)
  | _ => false

theorem cleanFitsWidth_sound {ty : SolType} {width : Nat} (h : cleanFitsWidth ty width = true)
    (x : Word) : (ty.clean x).val < 2 ^ width := by
  cases ty <;> simp only [cleanFitsWidth, Bool.and_eq_true, decide_eq_true_eq,
    reduceCtorEq] at h
  case bool =>
    have h1 : 1 < 2 ^ width := Nat.one_lt_two_pow (by omega)
    unfold SolType.clean
    split
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_of_lt h1)
    · rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt (by decide)]; exact h1
  case uintN n =>
    exact Nat.lt_of_lt_of_le (Proofs.NarrowArith.uintN_clean_val_lt h.1.1 h.1.2 x)
      (Nat.pow_le_pow_right (by decide) h.2)
  case address =>
    have hEq : SolType.address.clean x = (SolType.uintN 160).clean x := rfl
    rw [hEq]
    exact Nat.lt_of_lt_of_le (Proofs.NarrowArith.uintN_clean_val_lt (by decide) (by decide) x)
      (Nat.pow_le_pow_right (by decide) h)

/-- The model's bitwise splice of `vValExpr` into the word held by `curVar`: masked and shifted
    (`packedWriteExpr`), masked at offset zero (`packedWriteExprOffsetZero`), or, when every
    value cleaned at `ty` already fits the field (`cleanFitsWidth`), unmasked
    (`packedWritePrecleanedExpr`; the importer emits it for `bool` fields). -/
def checkPackedSpliceExpr (pb : PackedBits) (ty : SolType) (offsetZeroSimplified : Bool)
    (curVar : String) (vValExpr spliceExpr : Expr) : Bool :=
  (if offsetZeroSimplified then
    pb.offset == 0 && exprEq spliceExpr (packedWriteExprOffsetZero pb (.localVar curVar) vValExpr)
  else
    exprEq spliceExpr (packedWriteExpr pb (.localVar curVar) vValExpr)) ||
  (cleanFitsWidth ty pb.width &&
    exprEq spliceExpr (packedWritePrecleanedExpr pb (.localVar curVar) vValExpr))

/-- Split a list around the first top-level `.placeholder` into `some (prefix, suffix)`. -/
def splitAtPlaceholder : List SolStmt → Option (List SolStmt × List SolStmt)
  | [] => none
  | .placeholder :: rest => some ([], rest)
  | s :: rest =>
      match splitAtPlaceholder rest with
      | some (pre, suf) => some (s :: pre, suf)
      | none => none

theorem splitAtPlaceholder_eq {ss pre suf : List SolStmt}
    (h : splitAtPlaceholder ss = some (pre, suf)) :
    ss = pre ++ [.placeholder] ++ suf := by
  induction ss generalizing pre suf with
  | nil => cases h
  | cons s rest ih =>
      cases s <;> dsimp only [splitAtPlaceholder] at h
      case placeholder =>
        injection h with hPair
        rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
        rfl
      all_goals
        cases hRec : splitAtPlaceholder rest with
        | none => rw [hRec] at h; cases h
        | some pair =>
            rcases pair with ⟨p, q⟩
            rw [hRec] at h
            injection h with hPair
            rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
            rw [ih hRec]
            rfl

/-! ### Internal Call Prologue & Return-Discipline Helpers -/

mutual
def stmtHasReturn : SolStmt → Bool
  | .returnStmts _ => true
  | .block ss | .uncheckedBlock ss => stmtListHasReturn ss
  | .ifStmt _ t e => stmtListHasReturn t || stmtListHasReturn e
  | _ => false

def stmtListHasReturn : List SolStmt → Bool
  | [] => false
  | s :: rest => stmtHasReturn s || stmtListHasReturn rest
end

def listNoDupStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNoDupStrings xs

def extractCalleeInitArgExprsAux (retVerNames paramVerNames : List String) (idx : Nat) :
    List SolParam → List SolExpr → List String → List Stmt → Option (List Expr)
  | [], [], [], [] => some []
  | p :: ps, a :: as_, pVer :: pVers, (.letVar lhs rhs) :: rest =>
      if lhs != pVer then
        none
      else
        let priorBound := retVerNames ++ paramVerNames.take idx
        let rawCand? : Option Expr :=
          if solExprAlwaysCleanFor p.ty a then
            some rhs
          else
            match p.ty.base, rhs with
            | .uintN bits, .bitAnd vRaw m =>
                if bits < 256 && exprEq m (.literal (2 ^ bits - 1)) then some vRaw else none
            | .intN bits, .signextend i vRaw =>
                if 0 < bits && bits < 256 && exprEq i (.literal (bits / 8 - 1)) then some vRaw else none
            | .address, .bitAnd vRaw m =>
                if exprEq m (.literal (2 ^ 160 - 1)) then some vRaw else none
            | .bool, .logicalNot (.logicalNot vRaw) => some vRaw
            | .bytesN n, .bitAnd vRaw m =>
                if n != 32 && exprEq m (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n)))) then
                  some vRaw
                else
                  none
            | _, _ => none
        match rawCand? with
        | none => none
        | some vRaw =>
            if !(priorBound.all fun b => exprFreeOfLocal b vRaw) then
              none
            else
              match extractCalleeInitArgExprsAux retVerNames paramVerNames (idx + 1) ps as_ pVers rest with
              | some tailExprs => some (vRaw :: tailExprs)
              | none => none
  | _, _, _, _ => none

/-- Check expected Verity statement list initializing `calleeRetVerNames` to `0` and
    `calleeParamVerNames` to cleaned argument expressions, returning the `vArgExprs` list. -/
def extractCalleeInitArgExprs? (params : List SolParam) (args : List SolExpr)
    (retVerNames paramVerNames : List String) (initStmts : List Stmt) :
    Option (List Expr) :=
  if initStmts.length != retVerNames.length + paramVerNames.length then
    none
  else if params.length != paramVerNames.length || args.length != params.length then
    none
  else
    let retPart := initStmts.take retVerNames.length
    let paramPart := initStmts.drop retVerNames.length
    let retOk := (retVerNames.zip retPart).all fun (rName, st) =>
      stmtEq st (.letVar rName (.literal 0))
    if !retOk || paramPart.length != paramVerNames.length then
      none
    else
      extractCalleeInitArgExprsAux retVerNames paramVerNames 0 params args paramVerNames paramPart

def matchTupleAssigns : List (Option String) → List Stmt → Option (List Expr)
  | [], [] => some []
  | some vn :: restNs, (.assignVar lhs rhsE) :: restSt =>
      if lhs == vn then
        match matchTupleAssigns restNs restSt with
        | some es => some (rhsE :: es)
        | none => none
      else
        none
  | _, _ => none

/-! ### Bounded Index Loops (Avoiding Higher-Order `List.any`/`findSome?` around Structural Calls) -/

@[inline] def anyUpTo (bound : Nat) (f : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => f 0
    | n + 1 => go n || f (n + 1)
  go bound

theorem anyUpTo_eq_true_iff (bound : Nat) (f : Nat → Bool) :
    anyUpTo bound f = true ↔ ∃ i, i ≤ bound ∧ f i = true := by
  unfold anyUpTo
  induction bound with
  | zero =>
      simp only [anyUpTo.go]
      constructor
      · intro hf; exact ⟨0, Nat.le_refl 0, hf⟩
      · rintro ⟨i, hi, hf⟩
        have hEq : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hEq; exact hf
  | succ n ih =>
      simp only [anyUpTo.go, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨i, hi, hf⟩ | hf)
        · exact ⟨i, Nat.le_succ_of_le hi, hf⟩
        · exact ⟨n + 1, Nat.le_refl _, hf⟩
      · rintro ⟨i, hi, hf⟩
        by_cases hEq : i = n + 1
        · subst hEq; exact Or.inr hf
        · exact Or.inl ⟨i, by omega, hf⟩

@[inline] def findSomeUpTo {α : Type} (bound : Nat) (f : Nat → Option α) : Option α :=
  let rec go : Nat → Option α
    | 0 => f 0
    | n + 1 =>
        match go n with
        | some res => some res
        | none => f (n + 1)
  go bound

theorem findSomeUpTo_eq_some {α : Type} {bound : Nat} {f : Nat → Option α} {res : α}
    (h : findSomeUpTo bound f = some res) :
    ∃ i, i ≤ bound ∧ f i = some res := by
  unfold findSomeUpTo at h
  induction bound with
  | zero =>
      exact ⟨0, Nat.le_refl 0, h⟩
  | succ n ih =>
      simp only [findSomeUpTo.go] at h
      cases hGo : findSomeUpTo.go f n with
      | some r =>
          rw [hGo] at h
          injection h with hEq
          subst hEq
          rcases ih hGo with ⟨i, hi, hf⟩
          exact ⟨i, Nat.le_succ_of_le hi, hf⟩
      | none =>
          rw [hGo] at h
          exact ⟨n + 1, Nat.le_refl _, h⟩

@[inline] def anyList {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  let rec go : List α → Bool
    | [] => false
    | x :: rest => f x || go rest
  go xs

theorem anyList_eq_true_iff {α : Type} (xs : List α) (f : α → Bool) :
    anyList xs f = true ↔ ∃ x ∈ xs, f x = true := by
  unfold anyList
  induction xs with
  | nil =>
      simp [anyList.go]
  | cons x rest ih =>
      simp only [anyList.go, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · rintro (hx | ⟨y, hy, fy⟩)
        · exact ⟨x, Or.inl rfl, hx⟩
        · exact ⟨y, Or.inr hy, fy⟩
      · rintro ⟨y, rfl | hy, fy⟩
        · exact Or.inl fy
        · exact Or.inr ⟨y, hy, fy⟩

@[inline] def findSomeList {α β : Type} (xs : List α) (f : α → Option β) : Option β :=
  let rec go : List α → Option β
    | [] => none
    | x :: rest =>
        match f x with
        | some res => some res
        | none => go rest
  go xs

theorem findSomeList_eq_some {α β : Type} {xs : List α} {f : α → Option β} {res : β}
    (h : findSomeList xs f = some res) :
    ∃ x ∈ xs, f x = some res := by
  unfold findSomeList at h
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      simp only [findSomeList.go] at h
      cases hFx : f x with
      | some r =>
          rw [hFx] at h
          injection h with hEq
          subst hEq
          exact ⟨x, List.Mem.head rest, hFx⟩
      | none =>
          rw [hFx] at h
          rcases ih h with ⟨y, hy, fy⟩
          exact ⟨y, List.Mem.tail x hy, fy⟩

/-- A named top-level field the model writes with `Stmt.setStorage`: it resolves to the
    SolAST slot, is persistent, has no alias slots, and its packing matches the SolAST write. -/
def directFieldWriteOk (fields : List Field) (fieldName : String) (slotConst : Word)
    (packed : Option PackedBits) : Bool :=
  match findFieldWithResolvedSlot fields fieldName with
  | some (field, slot) =>
      slot == slotConst.val && !field.isTransient && field.aliasSlots.isEmpty &&
      decide (field.packedBits = packed)
  | none => false

theorem directFieldWriteOk_sound {fields : List Field} {fieldName : String} {slotConst : Word}
    {packed : Option PackedBits} (h : directFieldWriteOk fields fieldName slotConst packed = true) :
    ∃ field, findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val) ∧
      field.isTransient = false ∧ field.aliasSlots = [] ∧ field.packedBits = packed := by
  unfold directFieldWriteOk at h
  split at h
  · rename_i field slot hFind
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hSlot, hTr⟩, hAl⟩, hPk⟩
    exact ⟨field, hSlot ▸ hFind, hTr, hAl, hPk⟩
  · cases h

/-! ## 5. Mutual Structurally Recursive Certificate Validator -/

mutual

/-- Unified structurally recursive validator for `ExprCert` (`isMulti = false` for single-word
    `evalExprOne`, `isMulti = true` for multi-word `evalExpr`). -/
def verifyExprCoreWithFields (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String)
    (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (sExpr : SolExpr) (vPre : List Stmt) (vExprs : List Expr) (isMulti : Bool)
    (cert : ExprCert) : Bool :=
  match cert with
  | .lit =>
      match sExpr, vExprs with
      | .lit val ty, [vExpr] => vPre.isEmpty && exprEq vExpr (.literal (ty.clean val).val)
      | _, _ => false
  | .var verName cleaned =>
      match sExpr, vExprs with
      | .var solName ty, [vExpr] =>
          vPre.isEmpty && lmap.lookup solName == some verName &&
          if !cleaned then
            tyIsIdentityClean ty &&
            (exprEq vExpr (.localVar verName) || exprEq vExpr (.param verName))
          else
            exprEq vExpr (cleanVerityExpr ty (.localVar verName)) ||
            exprEq vExpr (cleanVerityExpr ty (.param verName))
      | _, _ => false
  | .immutable cleaned =>
      match sExpr, vExprs with
      | .immutable name ty, [vExpr] =>
          vPre.isEmpty &&
          if !cleaned then
            tyIsIdentityClean ty && exprEq vExpr (.immutable name)
          else
            exprEq vExpr (cleanVerityExpr ty (.immutable name))
      | _, _ => false
  | .env =>
      match sExpr, vExprs with
      | .env v, [vExpr] => vPre.isEmpty && exprEq vExpr (solEnvVarToVerityExpr v)
      | _, _ => false
  | .erc7201Root =>
      match sExpr, vExprs with
      | .erc7201Root slotConst _, [vExpr] => vPre.isEmpty && exprEq vExpr (.literal slotConst.val)
      | _, _ => false
  | .topSlot =>
      match sExpr, vExprs with
      | .topSlot slotConst _, [vExpr] => vPre.isEmpty && exprEq vExpr (.literal slotConst.val)
      | _, _ => false
  | .structFieldSlot baseCert explicitAddZero =>
      match sExpr, vExprs with
      | .structFieldSlot baseSol wordOffset _, [vExpr] =>
          if wordOffset == 0 && !explicitAddZero then
            verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel baseSol vPre [vExpr] false baseCert
          else
            match vExpr with
            | .add vBase offLit =>
                exprEq offLit (.literal wordOffset) &&
                verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel baseSol vPre [vBase] false baseCert
            | _ => false
      | _, _ => false
  | .mapIndex baseCert keyCert slotTmp baseCaptureTmp =>
      match sExpr, vExprs with
      | .mapIndex baseSol keySol _ _, [vExpr] =>
          exprEq vExpr (.localVar slotTmp) && lmap.disjointTarget slotTmp &&
          decide (3 ≤ vPre.length) &&
          let preRest := vPre.take (vPre.length - 3)
          let tail3 := vPre.drop (vPre.length - 3)
          match tail3 with
          | [.mstore z0 keyExpr, .mstore z32 baseSlotExpr, .letVar st (.keccak256 k0 k64)] =>
              st == slotTmp &&
              exprEq z0 (.literal 0) && exprEq z32 (.literal 32) &&
              exprEq k0 (.literal 0) && exprEq k64 (.literal 64) &&
              match baseCaptureTmp with
              | none =>
                  exprIndependentOfMemory baseSlotExpr &&
                  anyUpTo preRest.length fun i =>
                    let basePre := preRest.take i
                    let keyPre := preRest.drop i
                    exprPreservedAcrossStmts keyPre baseSlotExpr &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                      baseSol basePre [baseSlotExpr] false baseCert &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                      keySol keyPre [keyExpr] false keyCert
              | some baseTmp =>
                  lmap.disjointTarget baseTmp &&
                  exprEq baseSlotExpr (.localVar baseTmp) &&
                  decide (1 ≤ preRest.length) &&
                  anyUpTo (preRest.length - 1) fun i =>
                    match preRest.drop i with
                    | (.letVar bt baseExpr) :: keyPre =>
                        bt == baseTmp &&
                        !(stmtListAssignedVars keyPre).contains baseTmp &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                          baseSol (preRest.take i) [baseExpr] false baseCert &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                          keySol keyPre [keyExpr] false keyCert
                    | _ => false
          | _ => false
      | _, _ => false
  | .storageReadUnpacked slotCert cleaned =>
      match sExpr, vExprs with
      | .storageRead slotSol none ty, [vExpr] =>
          match extractStorageReadSlot? rawField ty cleaned vExpr with
          | some vSlotExpr =>
              verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                slotSol vPre [vSlotExpr] false slotCert
          | none => false
      | _, _ => false
  | .storageReadPacked slotCert offsetZeroSimplified =>
      match sExpr, vExprs with
      | .storageRead slotSol (some pb) ty, [vExpr] =>
          match extractPackedReadSlot? rawField pb ty offsetZeroSimplified vExpr with
          | some vSlotExpr =>
              verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                slotSol vPre [vSlotExpr] false slotCert
          | none => false
      | _, _ => false
  | .directStorageRead fieldName =>
      match vExprs with
      | [vExpr] =>
          vPre.isEmpty && exprEq vExpr (.storage fieldName) &&
          match sExpr with
          | .storageRead (.topSlot slotConst slotTy) none ty =>
              slotTy == ty && tyIsIdentityClean ty &&
              match findFieldWithResolvedSlot fields fieldName with
              | some (field, slot) =>
                  slot == slotConst.val && !field.isTransient && field.packedBits.isNone
              | none => false
          | .storageRead (.topSlot slotConst slotTy) (some pb) (.uintN bits) =>
              slotTy == .uintN bits && pb.width == bits && decide (bits < 256) &&
              Denote.packedBitsValid pb &&
              match findFieldWithResolvedSlot fields fieldName with
              | some (field, slot) =>
                  slot == slotConst.val && !field.isTransient && field.packedBits == some pb
              | none => false
          | _ => false
      | _ => false
  | .unOpPure argCert =>
      match sExpr, vExprs with
      | .unOp op ty checked sArg, [vExpr] =>
          match op with
          | .bitNot =>
              let eACands : List Expr :=
                match vExpr with
                | .bitNot eA => [eA]
                | .bitAnd (.bitNot eA) _ | .signextend _ (.bitNot eA) => [eA]
                | .logicalNot (.logicalNot (.bitNot eA)) => [eA]
                | _ => []
              anyList eACands fun eA =>
                exprEq vExpr (cleanVerityExpr ty (.bitNot eA)) &&
                solExprAlwaysCleanFor ty sArg &&
                verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg vPre [eA] false argCert
          | .logNot =>
              match vExpr with
              | .logicalNot vArg =>
                  (ty == .bool || solExprAlwaysCleanFor ty sArg) &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg vPre [vArg] false argCert
              | _ => false
          | .neg =>
              !(checked && !inUnchecked) &&
              match ty with
              | .intN bits =>
                  decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
                  match vExpr with
                  | .signextend idx (.sub z eA) =>
                      decide (bits < 256) && exprEq idx (.literal (bits / 8 - 1)) &&
                      exprEq z (.literal 0) && solExprAlwaysCleanFor (.intN bits) sArg &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg vPre [eA] false argCert
                  | .sub z eA =>
                      bits == 256 && exprEq z (.literal 0) &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg vPre [eA] false argCert
                  | _ => false
              | _ => false
      | _, _ => false
  | .unOpCheckedNeg argCert destTmp =>
      match sExpr, vExprs with
      | .unOp .neg (.intN bits) true sArg, [vExpr] =>
          !inUnchecked && decide (0 < bits ∧ bits ≤ 256) && (bits % 8 == 0) &&
          lmap.disjointTarget destTmp && exprEq vExpr (.localVar destTmp) &&
          decide (1 ≤ vPre.length) &&
          let lastStmt := vPre.drop (vPre.length - 1)
          let initPre := vPre.take (vPre.length - 1)
          let (preArg, hadZeroLet) :=
            if decide (1 ≤ initPre.length) then
              match initPre.drop (initPre.length - 1) with
              | [.letVar dt z] =>
                  if dt == destTmp && exprEq z (.literal 0) then
                    (initPre.take (initPre.length - 1), true)
                  else
                    (initPre, false)
              | _ => (initPre, false)
            else
              (initPre, false)
          match lastStmt with
          | [.ite (.eq eA minLit) [pStmt] [.assignVar dst negE]] =>
              dst == destTmp && isPanicStmtBool 0x11 pStmt &&
              exprEq minLit (.literal (2 ^ 256 - 2 ^ (bits - 1))) &&
              (!hadZeroLet || exprFreeOfLocal destTmp eA) &&
              exprEq negE (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) eA)
                           else .sub (.literal 0) eA) &&
              solExprAlwaysCleanFor (.intN bits) sArg &&
              verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg preArg [eA] false argCert
          | _ => false
      | _, _ => false
  | .binOpPure lhsCert rhsCert =>
      match sExpr, vExprs with
      | .binOp op ty checked sA sB, [vExpr] =>
          op != .logAnd && op != .logOr &&
          let effChecked := checked && !inUnchecked
          let pairs : List (Expr × Expr) :=
            match vExpr with
            | .add a b | .sub a b | .mul a b | .bitAnd a b | .bitOr a b | .bitXor a b
            | .eq a b | .lt a b | .gt a b | .le a b | .ge a b | .slt a b | .sgt a b =>
                [(a, b)] ++
                (match a with
                 | .add x y | .sub x y | .mul x y | .bitAnd x y | .bitOr x y | .bitXor x y => [(x, y)]
                 | .shl s v | .shr s v => [(v, s)]
                 | .externalCall _ [x, y] => [(x, y)]
                 | _ => [])
            | .shl s v | .shr s v | .sar s v => [(v, s)]
            | .signextend _ (.add x y) | .signextend _ (.sub x y) | .signextend _ (.mul x y) => [(x, y)]
            | .signextend _ (.shl s v) => [(v, s)]
            | .logicalNot (.eq x y) | .logicalNot (.sgt x y) | .logicalNot (.slt x y) => [(x, y)]
            | .logicalNot (.logicalNot (.shl s v)) | .logicalNot (.logicalNot (.shr s v)) => [(v, s)]
            | .logicalNot (.logicalNot (.bitAnd x y))
            | .logicalNot (.logicalNot (.bitOr x y))
            | .logicalNot (.logicalNot (.bitXor x y)) => [(x, y)]
            | .externalCall _ [x, y] => [(x, y)]
            | _ => []
          anyUpTo vPre.length fun i =>
            let preA := vPre.take i
            let preB := vPre.drop i
            anyList pairs fun (vA, vB) =>
              exprPreservedAcrossStmts preB vA &&
              checkPureBinOpShape op ty effChecked sA sB vA vB vExpr &&
              verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sA preA [vA] false lhsCert &&
              verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sB preB [vB] false rhsCert
      | _, _ => false
  | .binOpCheckedArith lhsCert rhsCert destTmp auxTmp =>
      match sExpr, vExprs with
      | .binOp op ty checked sA sB, [vExpr] =>
          op != .logAnd && op != .logOr &&
          exprEq vExpr (.localVar destTmp) && lmap.disjointTarget destTmp &&
          match auxTmp with
          | some auxVar =>
              decide (3 ≤ vPre.length) &&
              let preAB := vPre.take (vPre.length - 3)
              let tail3 := vPre.drop (vPre.length - 3)
              match tail3 with
              | [.letVar _ (.add eA eB), _, _] | [.letVar _ (.sub eA eB), _, _] =>
                  checkCheckedSignedNarrowTail op ty checked inUnchecked lmap auxVar destTmp
                    sA sB eA eB tail3 &&
                  solExprAlwaysCleanFor ty sA && solExprAlwaysCleanFor ty sB &&
                  anyUpTo preAB.length fun i =>
                    let preA := preAB.take i
                    let preB := preAB.drop i
                    exprPreservedAcrossStmts preB eA &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sA preA [eA] false lhsCert &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sB preB [eB] false rhsCert
              | _ => false
          | none =>
              decide (1 ≤ vPre.length) &&
              let guardList := vPre.drop (vPre.length - 1)
              let initPre := vPre.take (vPre.length - 1)
              let (preAB, hadZeroLet) :=
                if decide (1 ≤ initPre.length) then
                  match initPre.drop (initPre.length - 1) with
                  | [.letVar dt z] =>
                      if dt == destTmp && exprEq z (.literal 0) then
                        (initPre.take (initPre.length - 1), true)
                      else
                        (initPre, false)
                  | _ => (initPre, false)
                else
                  (initPre, false)
              match guardList with
              | [guardStmt] =>
                  let pair? : Option (Expr × Expr) :=
                    match guardStmt with
                    | .ite _ _ [.assignVar _ (.add a b)]
                    | .ite _ _ [.assignVar _ (.sub a b)]
                    | .ite _ _ [.assignVar _ (.div a b)]
                    | .ite _ _ [.assignVar _ (.mod a b)]
                    | .ite _ _ [.assignVar _ (.smod a b)]
                    | .ite _ [.assignVar _ (.mul a b)] _
                    | .ite _ [.ite _ _ [.assignVar _ (.mul a b)]] _
                    | .ite _ _ [.ite _ _ [.assignVar _ (.sdiv a b)]] => some (a, b)
                    | _ => none
                  match pair? with
                  | none => false
                  | some (vA, vB) =>
                      (!hadZeroLet || (exprFreeOfLocal destTmp vA && exprFreeOfLocal destTmp vB)) &&
                      solExprAlwaysCleanFor ty sA && solExprAlwaysCleanFor ty sB &&
                      checkCheckedBinOpGuard op ty checked inUnchecked destTmp sA sB vA vB guardStmt &&
                      anyUpTo preAB.length fun i =>
                        let preA := preAB.take i
                        let preB := preAB.drop i
                        exprPreservedAcrossStmts preB vA &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sA preA [vA] false lhsCert &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sB preB [vB] false rhsCert
              | _ => false
      | _, _ => false
  | .binOpShortCircuit lhsCert rhsCert destTmp =>
      match sExpr, vExprs with
      | .binOp .logAnd _ _ lhs rhs, [vExpr] =>
          exprEq vExpr (.localVar destTmp) && lmap.disjointTarget destTmp &&
          ((match vPre with
            | (.letVar dt z) :: rest =>
                dt == destTmp && exprEq z (.literal 0) && decide (1 ≤ rest.length) &&
                let vLhsPre := rest.take (rest.length - 1)
                match rest.drop (rest.length - 1) with
                | [.ite vLhs rhsBranch []] =>
                    !(stmtListAssignedVars vLhsPre).contains destTmp &&
                    decide (1 ≤ rhsBranch.length) &&
                    let vRhsPre := rhsBranch.take (rhsBranch.length - 1)
                    match rhsBranch.drop (rhsBranch.length - 1) with
                    | [.assignVar dt2 (.logicalNot (.eq vRhs z2))] =>
                        dt2 == destTmp && exprEq z2 (.literal 0) &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel lhs vLhsPre [vLhs] false lhsCert &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel rhs vRhsPre [vRhs] false rhsCert
                    | _ => false
                | _ => false
            | _ => false) ||
           (decide (2 ≤ vPre.length) &&
            let vLhsPre := vPre.take (vPre.length - 2)
            match vPre.drop (vPre.length - 2) with
            | [.letVar dt vLhs, .ite vLhs2 rhsBranch []] =>
                dt == destTmp && exprEq vLhs vLhs2 &&
                exprFreeOfLocal destTmp vLhs &&
                solExprAlwaysCleanFor .bool rhs &&
                decide (1 ≤ rhsBranch.length) &&
                let vRhsPre := rhsBranch.take (rhsBranch.length - 1)
                match rhsBranch.drop (rhsBranch.length - 1) with
                | [.assignVar dt2 vRhs] =>
                    dt2 == destTmp &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel lhs vLhsPre [vLhs] false lhsCert &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel rhs vRhsPre [vRhs] false rhsCert
                | _ => false
            | _ => false))
      | .binOp .logOr _ _ lhs rhs, [vExpr] =>
          exprEq vExpr (.localVar destTmp) && lmap.disjointTarget destTmp &&
          ((match vPre with
            | (.letVar dt o) :: rest =>
                dt == destTmp && exprEq o (.literal 1) && decide (1 ≤ rest.length) &&
                let vLhsPre := rest.take (rest.length - 1)
                match rest.drop (rest.length - 1) with
                | [.ite vLhs [] rhsBranch] =>
                    !(stmtListAssignedVars vLhsPre).contains destTmp &&
                    decide (1 ≤ rhsBranch.length) &&
                    let vRhsPre := rhsBranch.take (rhsBranch.length - 1)
                    match rhsBranch.drop (rhsBranch.length - 1) with
                    | [.assignVar dt2 (.logicalNot (.eq vRhs z2))] =>
                        dt2 == destTmp && exprEq z2 (.literal 0) &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel lhs vLhsPre [vLhs] false lhsCert &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel rhs vRhsPre [vRhs] false rhsCert
                    | _ => false
                | _ => false
            | _ => false) ||
           (decide (2 ≤ vPre.length) &&
            let vLhsPre := vPre.take (vPre.length - 2)
            match vPre.drop (vPre.length - 2) with
            | [.letVar dt vLhs, .ite vLhs2 [] rhsBranch] =>
                dt == destTmp && exprEq vLhs vLhs2 &&
                exprFreeOfLocal destTmp vLhs &&
                solExprAlwaysCleanFor .bool lhs && solExprAlwaysCleanFor .bool rhs &&
                decide (1 ≤ rhsBranch.length) &&
                let vRhsPre := rhsBranch.take (rhsBranch.length - 1)
                match rhsBranch.drop (rhsBranch.length - 1) with
                | [.assignVar dt2 vRhs] =>
                    dt2 == destTmp &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel lhs vLhsPre [vLhs] false lhsCert &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel rhs vRhsPre [vRhs] false rhsCert
                | _ => false
            | _ => false))
      | _, _ => false
  | .castScalar argCert =>
      match sExpr, vExprs with
      | .cast fromTy toTy sArg, [vExpr] =>
          let cands : List Expr :=
            [vExpr] ++
            (match vExpr with
             | .bitAnd a _ | .signextend _ a | .shr _ a | .shl _ a => [a]
             | .logicalNot (.logicalNot a) => [a]
             | _ => []) ++
            (match vExpr with
             | .bitAnd (.shr _ a) _ | .bitAnd (.shl _ a) _
             | .bitAnd (.bitAnd a _) _ | .signextend _ (.bitAnd a _) => [a]
             | _ => [])
          anyList cands fun vArg =>
            checkScalarCastShape fromTy toTy sArg vArg vExpr &&
            verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg vPre [vArg] false argCert
      | _, _ => false
  | .castEnum argCert destTmp =>
      match sExpr, vExprs with
      | .cast fromTy (.enumTy maxVal) sArg, [vExpr] =>
          let notBytes := match fromTy.base with | .bytesN _ => false | _ => true
          notBytes && decide (maxVal + 1 < 2 ^ 256) && solExprAlwaysCleanFor fromTy sArg &&
          match destTmp with
          | none =>
              decide (1 ≤ vPre.length) &&
              let preArg := vPre.take (vPre.length - 1)
              match vPre.drop (vPre.length - 1) with
              | [.ite (.lt eIn lim) [] [pStmt]] =>
                  exprEq lim (.literal (maxVal + 1)) && isPanicStmtBool 0x21 pStmt &&
                  exprEq eIn vExpr &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg preArg [vExpr] false argCert
              | _ => false
          | some dest =>
              lmap.disjointTarget dest && exprEq vExpr (.localVar dest) &&
              decide (1 ≤ vPre.length) &&
              let lastList := vPre.drop (vPre.length - 1)
              let initPre := vPre.take (vPre.length - 1)
              let (preArg, hadZeroLet) :=
                if decide (1 ≤ initPre.length) then
                  match initPre.drop (initPre.length - 1) with
                  | [.letVar dt z] =>
                      if dt == dest && exprEq z (.literal 0) then
                        (initPre.take (initPre.length - 1), true)
                      else
                        (initPre, false)
                  | _ => (initPre, false)
                else
                  (initPre, false)
              match lastList with
              | [.ite (.lt eIn lim) [.assignVar dst eIn2] [pStmt]] =>
                  dst == dest && exprEq eIn eIn2 &&
                  exprEq lim (.literal (maxVal + 1)) && isPanicStmtBool 0x21 pStmt &&
                  (!hadZeroLet || exprFreeOfLocal dest eIn) &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sArg preArg [eIn] false argCert
              | _ => false
      | _, _ => false
  | .condPure condCert thenCert elseCert =>
      match sExpr, vExprs with
      | .cond condE thenE elseE, [.ite vCond vThen vElse] =>
          solExprStatePreserving thenE && solExprStatePreserving elseE &&
          verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel condE vPre [vCond] false condCert &&
          verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel thenE [] [vThen] false thenCert &&
          verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel elseE [] [vElse] false elseCert
      | _, _ => false
  | .condBranch condCert thenCert elseCert destTmp =>
      match sExpr, vExprs with
      | .cond condE thenE elseE, [vExpr] =>
          lmap.disjointTarget destTmp && exprEq vExpr (.localVar destTmp) &&
          decide (1 ≤ vPre.length) &&
          let lastList := vPre.drop (vPre.length - 1)
          let initPre := vPre.take (vPre.length - 1)
          let (vCondPre, hadZeroLet) :=
            if decide (1 ≤ initPre.length) then
              match initPre.drop (initPre.length - 1) with
              | [.letVar dt z] =>
                  if dt == destTmp && exprEq z (.literal 0) then
                    (initPre.take (initPre.length - 1), true)
                  else
                    (initPre, false)
              | _ => (initPre, false)
            else
              (initPre, false)
          match lastList with
          | [.ite vCond tBr eBr] =>
              (!hadZeroLet || exprFreeOfLocal destTmp vCond) &&
              decide (1 ≤ tBr.length) && decide (1 ≤ eBr.length) &&
              match tBr.drop (tBr.length - 1), eBr.drop (eBr.length - 1) with
              | [.assignVar dtT vThen], [.assignVar dtE vElse] =>
                  dtT == destTmp && dtE == destTmp &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                    condE vCondPre [vCond] false condCert &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                    thenE (tBr.take (tBr.length - 1)) [vThen] false thenCert &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                    elseE (eBr.take (eBr.length - 1)) [vElse] false elseCert
              | _, _ => false
          | _ => false
      | _, _ => false
  | .internalCall argCerts calleeParamVerNames calleeRetVerNames bodyCert =>
      (isMulti || calleeRetVerNames.length == 1) &&
      match fuel, sExpr with
      | fuel' + 1, .internalCall callee args retTys =>
          match c.findFn? callee with
          | none => false
          | some calleeFn =>
              match prepareModifiedBody c calleeFn.modifiers calleeFn.body with
              | none => false
              | some (outerStmts, innerBody?) =>
                  let frameVars := calleeRetVerNames ++ calleeParamVerNames
                  let initLen := frameVars.length
                  exprListEq vExprs (calleeRetVerNames.map .localVar) &&
                  retTys == calleeFn.returns.map (·.ty) &&
                  calleeRetVerNames.length == calleeFn.returns.length &&
                  calleeParamVerNames.length == calleeFn.params.length &&
                  args.length == calleeFn.params.length &&
                  listNoDupStrings frameVars &&
                  frameVars.all lmap.disjointTarget &&
                  !stmtListHasReturn outerStmts &&
                  (match innerBody? with | none => true | some ib => !stmtListHasReturn ib) &&
                  calleeFn.returns.all (fun r => !r.name.isEmpty && tyIsIdentityClean r.ty) &&
                  anyUpTo vPre.length fun i =>
                    let vArgsPre := vPre.take i
                    let afterArgs := vPre.drop i
                    decide (initLen ≤ afterArgs.length) &&
                    let vInit := afterArgs.take initLen
                    let vCalleeBody := afterArgs.drop initLen
                    (stmtListAssignedVars vCalleeBody).all lmap.disjointTarget &&
                    match extractCalleeInitArgExprs? calleeFn.params args
                        calleeRetVerNames calleeParamVerNames vInit with
                    | none => false
                    | some expectedArgExprs =>
                        -- The argument expressions are read off the callee's parameter
                        -- `let`s, so any argument certificate kind can be checked against
                        -- them (storage reads, pure operators, nested calls, ...).
                        checkExprCertListExplicit fields c errs rawField inUnchecked lmap fuel
                          args vArgsPre expectedArgExprs argCerts &&
                        let calleeLmapIn :=
                          LocalBindings.buildParamsBindings
                            (LocalBindings.buildParamsBindings [] calleeFn.returns calleeRetVerNames)
                            calleeFn.params calleeParamVerNames
                        match verifyStmtCertWithFields fields c errs rawField false innerBody?
                            calleeLmapIn fuel' outerStmts vCalleeBody bodyCert with
                        | none => false
                        | some calleeLmapOut =>
                            (calleeFn.returns.zip calleeRetVerNames).all fun (r, rVer) =>
                              calleeLmapOut.lookup r.name == some rVer
      | _, _ => false
  | .assumedExpr tag argCerts certPre certExprs =>
      -- CRITICAL ANTI-CHEATING INVARIANT: ONLY `SolExpr.assumedExpr` can match!
      match sExpr with
      | .assumedExpr tag' args retTys =>
          (isMulti || certExprs.length == 1) &&
          tag == tag' && tag.status == .assumed &&
          exprListEq vExprs certExprs &&
          certExprs.length == retTys.length &&
          decide (certPre.length ≤ vPre.length) &&
          let splitIdx := vPre.length - certPre.length
          stmtListEq (vPre.drop splitIdx) certPre &&
          (verifyExprCertListWithFields fields c errs rawField inUnchecked lmap fuel
            args (vPre.take splitIdx) argCerts).isSome
      | _ => false
  | .withDeadTempLet tmpName rhs inner =>
      match vExprs with
      | [vExpr] =>
          lmap.disjointTarget tmpName &&
          ((exprEq vExpr (.localVar tmpName) && decide (1 ≤ vPre.length) &&
            match vPre.drop (vPre.length - 1) with
            | [.letVar tn rhs'] =>
                tn == tmpName && exprEq rhs' rhs &&
                verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                  sExpr (vPre.take (vPre.length - 1)) [rhs] false inner
            | _ => false) ||
           (match vPre with
            | (.letVar tn rhs') :: innerPre =>
                tn == tmpName && exprEq rhs' rhs && exprAlwaysEvaluates rhs &&
                verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                  sExpr innerPre [vExpr] false inner
            | _ => false))
      | _ => false
  | .inlinedCall inner =>
      match sExpr, vExprs with
      | .internalCall f args retTys, [_] =>
          !inUnchecked && decide (0 < fuel) &&
          match c.findFn? f with
          | some fn =>
              match Inline.paramSubstOf fn.params args with
              | some σ =>
                  match Inline.inlineCallee fn σ with
                  | some e' =>
                      Inline.inlineCallOk fn retTys &&
                      (Inline.calleeResultExprs fn).all (fun x =>
                        retTys.all (fun rt => solExprAlwaysCleanFor rt x)) &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel
                        e' vPre vExprs isMulti inner
                  | none => false
              | none => false
          | none => false
      | _, _ => false
  | .cleaned ty inner =>
      match vExprs with
      | [vExpr] =>
          let cands : List Expr :=
            match vExpr with
            | .bitAnd v _ | .signextend _ v => [v]
            | .logicalNot (.logicalNot v) => [v]
            | _ => []
          solExprAlwaysCleanFor ty sExpr &&
          anyList cands (fun v =>
            exprEq vExpr (cleanVerityExpr ty v) &&
            verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sExpr vPre [v] false
              inner)
      | _ => false

/-- Left-to-right expression-list certificate validator synthesising canonical `vArgExprs`. -/
def verifyExprCertListWithFields (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String)
    (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (es : List SolExpr) (vArgsPre : List Stmt) (certs : ExprCertList) : Option (List Expr) :=
  match certs with
  | .nil =>
      if es.isEmpty && vArgsPre.isEmpty then some [] else none
  | .cons hd tl =>
      match es with
      | [] => none
      | e :: rest =>
          let altCands : List Expr :=
            match hd, e with
            | .lit, .lit val ty => [.literal (ty.clean val).val]
            | .var verName false, .var _ _ => [.localVar verName, .param verName]
            | .var verName true, .var _ ty =>
                [cleanVerityExpr ty (.localVar verName), cleanVerityExpr ty (.param verName)]
            | .immutable false, .immutable name _ => [.immutable name]
            | .immutable true, .immutable name ty => [cleanVerityExpr ty (.immutable name)]
            | .env, .env v => [solEnvVarToVerityExpr v]
            | .erc7201Root, .erc7201Root sc _ => [.literal sc.val]
            | .topSlot, .topSlot sc _ => [.literal sc.val]
            | .mapIndex _ _ slotTmp _, _ => [.localVar slotTmp]
            | .directStorageRead fName, _ => [.storage fName]
            | .unOpCheckedNeg _ destTmp, _ => [.localVar destTmp]
            | .binOpCheckedArith _ _ destTmp _, _ => [.localVar destTmp]
            | .binOpShortCircuit _ _ destTmp, _ => [.localVar destTmp]
            | .castEnum _ (some destTmp), _ => [.localVar destTmp]
            | .condBranch _ _ _ destTmp, _ => [.localVar destTmp]
            | .internalCall _ _ [retVar] _, _ => [.localVar retVar]
            | .assumedExpr _ _ _ [ce], _ => [ce]
            | .withDeadTempLet tmpName _ _, _ => [.localVar tmpName]
            | _, _ => []
          findSomeUpTo vArgsPre.length fun i =>
            let vPre := vArgsPre.take i
            let vRestPre := vArgsPre.drop i
            findSomeList altCands fun cand =>
              if exprPreservedAcrossStmts vRestPre cand &&
                  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel e vPre [cand] false hd then
                match verifyExprCertListWithFields fields c errs rawField inUnchecked lmap fuel rest vRestPre tl with
                | some tailExprs => some (cand :: tailExprs)
                | none => none
              else
                none

/-- Explicit `(vArgsPre, vArgExprs)` expression-list validator. -/
def checkExprCertListExplicit (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String)
    (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (es : List SolExpr) (vArgsPre : List Stmt) (vArgExprs : List Expr)
    (certs : ExprCertList) : Bool :=
  match certs with
  | .nil => es.isEmpty && vArgExprs.isEmpty && vArgsPre.isEmpty
  | .cons hd tl =>
      match es, vArgExprs with
      | e :: rest, vE :: vRest =>
          anyUpTo vArgsPre.length fun i =>
            let vPre := vArgsPre.take i
            let vRestPre := vArgsPre.drop i
            exprPreservedAcrossStmts vRestPre vE &&
            verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel e vPre [vE] false hd &&
            checkExprCertListExplicit fields c errs rawField inUnchecked lmap fuel rest vRestPre vRest tl
      | _, _ => false

/-- Statement-slice certificate validator returning `some lmapOut` on acceptance and `none` on rejection. -/
def verifyStmtCertWithFields (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmapIn : LocalBindings) (fuel : Nat)
    (sStmts : List SolStmt) (vStmts : List Stmt) (cert : StmtCert) : Option LocalBindings :=
  match cert with
  | .nil =>
      if sStmts.isEmpty && vStmts.isEmpty then some lmapIn else none
  | .seq headCert tailCert =>
      findSomeUpTo sStmts.length fun i =>
        findSomeUpTo vStmts.length fun j =>
          match verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
              lmapIn fuel (sStmts.take i) (vStmts.take j) headCert with
          | some lmapMid =>
              verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
                lmapMid fuel (sStmts.drop i) (vStmts.drop j) tailCert
          | none => none
  | .skip =>
      match sStmts with
      | [.skip] => if vStmts.isEmpty then some lmapIn else none
      | _ => none
  | .block inner =>
      match sStmts with
      | [.block ss] =>
          match verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
              lmapIn fuel ss vStmts inner with
          | some lmapInner => some (lmapIn.inter lmapInner)
          | none => none
      | _ => none
  | .uncheckedBlock inner =>
      match sStmts with
      | [.uncheckedBlock ss] =>
          match verifyStmtCertWithFields fields c errs rawField true innerBody
              lmapIn fuel ss vStmts inner with
          | some lmapInner => some (lmapIn.inter lmapInner)
          | none => none
      | _ => none
  | .declLocalNone verName =>
      match sStmts, vStmts with
      | [.declLocal solName _ none], [.letVar vn z] =>
          if vn == verName && exprEq z (.literal 0) && lmapIn.disjointTarget verName then
            some (lmapIn.insert solName verName)
          else
            none
      | _, _ => none
  | .declLocalSome verName initCert =>
      match sStmts with
      | [.declLocal solName ty (some initExpr)] =>
          if lmapIn.disjointTarget verName && decide (1 ≤ vStmts.length) then
            let vPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.letVar vn vExpr] =>
                if vn == verName then
                  let rawCands : List Expr :=
                    [vExpr] ++
                    (match vExpr with
                     | .bitAnd a _ | .signextend _ a => [a]
                     | .logicalNot (.logicalNot a) => [a]
                     | _ => [])
                  let okDecl :=
                    anyList rawCands fun vInit =>
                      matchCleanedExpr ty initExpr vInit vExpr &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                        initExpr vPre [vInit] false initCert
                  if okDecl then some (lmapIn.insert solName verName) else none
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .assignLocal verName rhsCert =>
      match sStmts with
      | [.assignLocal solName ty rhs] =>
          if lmapIn.lookup solName == some verName && lmapIn.injectiveOn &&
              decide (1 ≤ vStmts.length) then
            let vPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.assignVar vn vExpr] =>
                if vn == verName then
                  let rawCands : List Expr :=
                    [vExpr] ++
                    (match vExpr with
                     | .bitAnd a _ | .signextend _ a => [a]
                     | .logicalNot (.logicalNot a) => [a]
                     | _ => [])
                  let okAssign :=
                    anyList rawCands fun vRhs =>
                      matchCleanedExpr ty rhs vRhs vExpr &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                        rhs vPre [vRhs] false rhsCert
                  if okAssign then some lmapIn else none
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .assignTuple verNames rhsCert =>
      match sStmts with
      | [.assignTuple solNames rhs] =>
          if lmapIn.injectiveOn && tupleTargetsAlignedBool lmapIn solNames verNames then
            let assignCount := (verNames.filter Option.isSome).length
            if decide (assignCount ≤ vStmts.length) then
              let vPre := vStmts.take (vStmts.length - assignCount)
              let tailAssigns := vStmts.drop (vStmts.length - assignCount)
              let vExprs? : Option (List Expr) :=
                match rhsCert with
                | .internalCall _ _ rNs _ => some (rNs.map Expr.localVar)
                | .assumedExpr _ _ _ cExprs => some cExprs
                | _ => matchTupleAssigns verNames tailAssigns
              match vExprs? with
              | some vExprs =>
                  if vExprs.length == verNames.length &&
                      stmtListEq tailAssigns (zipTupleAssignStmts verNames vExprs) &&
                      verNames.all (fun vOpt =>
                        match vOpt with
                        | none => true
                        | some vn => vExprs.all (exprFreeOfLocal vn)) &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                        rhs vPre vExprs true rhsCert then
                    some lmapIn
                  else
                    none
              | none => none
            else
              none
          else
            none
      | _ => none
  | .storageWriteUnpacked slotCert valCert =>
      match sStmts with
      | [.storageWrite slotSol none ty rhs] =>
          if decide (1 ≤ vStmts.length) then
            let preSV := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.setStorageArrayElement rf vSlotExpr vValExpr] =>
                let rawCands : List Expr :=
                  [vValExpr] ++
                  (match vValExpr with
                   | .bitAnd a _ | .signextend _ a => [a]
                   | .logicalNot (.logicalNot a) => [a]
                   | _ => [])
                let ok :=
                  rf == rawField &&
                  anyUpTo preSV.length fun i =>
                    -- value first (solc order), then the slot
                    let preVal := preSV.take i
                    let preSlot := preSV.drop i
                    exprPreservedAcrossStmts preSlot vValExpr &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                      slotSol preSlot [vSlotExpr] false slotCert &&
                    anyList rawCands fun vRawVal =>
                      matchCleanedExpr ty rhs vRawVal vValExpr &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                        rhs preVal [vRawVal] false valCert
                if ok then some lmapIn else none
            | _ => none
          else
            none
      | _ => none
  | .storageWritePacked slotCert valCert slotTmp curTmp offsetZeroSimplified =>
      match sStmts with
      | [.storageWrite slotSol (some pb) ty rhs] =>
          if !(Denote.packedBitsValid pb) then
            none
          else
            let ok3 : Bool :=
              decide (3 ≤ vStmts.length) && curTmp != slotTmp &&
              lmapIn.disjointTarget slotTmp && lmapIn.disjointTarget curTmp &&
              let preSV := vStmts.take (vStmts.length - 3)
              match vStmts.drop (vStmts.length - 3) with
              | [.letVar st1 vSlotExpr,
                 .letVar ct1 (.storageArrayElement rf1 (.localVar st2)),
                 .setStorageArrayElement rf2 (.localVar st3) spliceExpr] =>
                  st1 == slotTmp && st2 == slotTmp && st3 == slotTmp &&
                  ct1 == curTmp && rf1 == rawField && rf2 == rawField &&
                  let valCand? : Option Expr :=
                    match spliceExpr with
                    | .bitOr _ (.shl _ (.bitAnd v _)) => some v
                    | .bitOr _ (.bitAnd v _) => some v
                    | .bitOr _ (.shl _ v) => some v
                    | .bitOr _ v => some v
                    | _ => none
                  match valCand? with
                  | none => false
                  | some vValExpr =>
                      checkPackedSpliceExpr pb ty offsetZeroSimplified curTmp vValExpr spliceExpr &&
                      exprIndependentOfBinding slotTmp vValExpr &&
                      exprIndependentOfBinding curTmp vValExpr &&
                      let rawCands : List Expr :=
                        [vValExpr] ++
                        (match vValExpr with
                         | .bitAnd a _ | .signextend _ a => [a]
                         | .logicalNot (.logicalNot a) => [a]
                         | _ => [])
                      anyUpTo preSV.length fun i =>
                        -- value first (solc order), then the slot
                        let preVal := preSV.take i
                        let preSlot := preSV.drop i
                        exprPreservedAcrossStmts preSlot vValExpr &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                          slotSol preSlot [vSlotExpr] false slotCert &&
                        anyList rawCands fun vRawVal =>
                          matchCleanedExpr ty rhs vRawVal vValExpr &&
                          verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                            rhs preVal [vRawVal] false valCert
              | _ => false
            let ok2 : Bool :=
              slotTmp.isEmpty && decide (2 ≤ vStmts.length) &&
              lmapIn.disjointTarget curTmp &&
              let preSV := vStmts.take (vStmts.length - 2)
              match vStmts.drop (vStmts.length - 2) with
              | [.letVar ct1 (.storageArrayElement rf1 vSlotExpr),
                 .setStorageArrayElement rf2 vSlotExpr2 spliceExpr] =>
                  ct1 == curTmp && rf1 == rawField && rf2 == rawField &&
                  exprEq vSlotExpr vSlotExpr2 &&
                  exprIndependentOfBinding curTmp vSlotExpr &&
                  let valCand? : Option Expr :=
                    match spliceExpr with
                    | .bitOr _ (.shl _ (.bitAnd v _)) => some v
                    | .bitOr _ (.bitAnd v _) => some v
                    | .bitOr _ (.shl _ v) => some v
                    | .bitOr _ v => some v
                    | _ => none
                  match valCand? with
                  | none => false
                  | some vValExpr =>
                      checkPackedSpliceExpr pb ty offsetZeroSimplified curTmp vValExpr spliceExpr &&
                      exprIndependentOfBinding curTmp vValExpr &&
                      let rawCands : List Expr :=
                        [vValExpr] ++
                        (match vValExpr with
                         | .bitAnd a _ | .signextend _ a => [a]
                         | .logicalNot (.logicalNot a) => [a]
                         | _ => [])
                      anyUpTo preSV.length fun i =>
                        -- value first (solc order), then the slot
                        let preVal := preSV.take i
                        let preSlot := preSV.drop i
                        exprPreservedAcrossStmts preSlot vValExpr &&
                        verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                          slotSol preSlot [vSlotExpr] false slotCert &&
                        anyList rawCands fun vRawVal =>
                          matchCleanedExpr ty rhs vRawVal vValExpr &&
                          verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                            rhs preVal [vRawVal] false valCert
              | _ => false
            if ok3 || ok2 then some lmapIn else none
      | _ => none
  | .directStorageWrite fieldName valCert =>
      match sStmts with
      | [.storageWrite (.topSlot slotConst slotTy) packed ty rhs] =>
          if slotTy == ty && directFieldWriteOk fields fieldName slotConst packed &&
              decide (1 ≤ vStmts.length) then
            let vPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.setStorage fn vValExpr] =>
                let rawCands : List Expr :=
                  [vValExpr] ++
                  (match vValExpr with
                   | .bitAnd a _ | .signextend _ a => [a]
                   | .logicalNot (.logicalNot a) => [a]
                   | _ => [])
                if fn == fieldName &&
                    anyList rawCands (fun vRaw =>
                      matchCleanedExpr ty rhs vRaw vValExpr &&
                      verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                        rhs vPre [vRaw] false valCert) then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .ifStmt condCert thenCert elseCert =>
      match sStmts with
      | [.ifStmt cond thenBr elseBr] =>
          if decide (1 ≤ vStmts.length) then
            let vCondPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.ite vCondExpr vThen vElse] =>
                if verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                    cond vCondPre [vCondExpr] false condCert then
                  match verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
                      lmapIn fuel thenBr vThen thenCert,
                    verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
                      lmapIn fuel elseBr vElse elseCert with
                  | some lmapThen, some lmapElse => some (lmapThen.inter lmapElse)
                  | _, _ => none
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .reqString condCert =>
      match sStmts with
      | [.reqString cond msg] =>
          if decide (1 ≤ vStmts.length) then
            let vCondPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.require vCondExpr msg'] =>
                if msg == msg' &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                      cond vCondPre [vCondExpr] false condCert then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .reqEmptyIte condCert =>
      match sStmts with
      | [.reqEmpty cond] =>
          if decide (1 ≤ vStmts.length) then
            let vCondPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.ite vCondExpr [] [.revertEmpty]] =>
                if verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                    cond vCondPre [vCondExpr] false condCert then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .revertEmpty =>
      match sStmts, vStmts with
      | [.reqEmpty (.lit w .bool)], [.revertEmpty] => if w.val == 0 then some lmapIn else none
      | _, _ => none
  | .reqErrorIte condCert argCerts =>
      -- `solc` evaluates the error arguments even when `cond` holds; the Verity `if`
      -- evaluates them only on failure, so only arguments with an empty Verity
      -- prelude (no effects, cannot revert) are accepted.
      match sStmts with
      | [.reqError cond errName args] =>
          if validCustomErrorBool c.errors errName args.length &&
              errorTableAgreesAt c.errors errs errName && decide (1 ≤ vStmts.length) then
            let vCondPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.ite vCondExpr [] [.revertError errName' vArgExprs]] =>
                if errName == errName' &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                      cond vCondPre [vCondExpr] false condCert &&
                    checkExprCertListExplicit fields c errs rawField inUnchecked lmapIn fuel
                      args [] vArgExprs argCerts then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .reqErrorDirect condCert argCerts =>
      -- Same eager-versus-lazy argument constraint as `reqErrorIte`: empty prelude.
      match sStmts with
      | [.reqError cond errName args] =>
          if validCustomErrorBool c.errors errName args.length &&
              errorTableAgreesAt c.errors errs errName && decide (1 ≤ vStmts.length) then
            let vCondPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.requireError vCondExpr errName' vArgExprs] =>
                if errName == errName' &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                      cond vCondPre [vCondExpr] false condCert &&
                    checkExprCertListExplicit fields c errs rawField inUnchecked lmapIn fuel
                      args [] vArgExprs argCerts then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .revertError argCerts =>
      match sStmts with
      | [.revertError errName args] =>
          if validCustomErrorBool c.errors errName args.length &&
              errorTableAgreesAt c.errors errs errName && decide (1 ≤ vStmts.length) then
            let vArgsPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.revertError errName' vArgExprs] =>
                if errName == errName' &&
                    checkExprCertListExplicit fields c errs rawField inUnchecked lmapIn fuel
                      args vArgsPre vArgExprs argCerts then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .assertStmt condCert =>
      match sStmts with
      | [.assertStmt cond] =>
          if decide (1 ≤ vStmts.length) then
            let vCondPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.ite vCondExpr [] [.panicCode codeExpr]] =>
                if exprEq codeExpr (.literal 0x01) &&
                    verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                      cond vCondPre [vCondExpr] false condCert then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .emitEvent argCerts =>
      match sStmts with
      | [.emitEvent eventName args] =>
          if decide (1 ≤ vStmts.length) then
            let vArgsPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.emit eventName' vArgExprs] =>
                if eventName == eventName' &&
                    checkExprCertListExplicit fields c errs rawField inUnchecked lmapIn fuel
                      args vArgsPre vArgExprs argCerts then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .exprStmt exprCert =>
      match sStmts with
      | [.exprStmt e] =>
          let vExprsCands : List (List Expr) :=
            match exprCert, e with
            | .internalCall _ _ retVars _, _ => [retVars.map Expr.localVar]
            | .assumedExpr _ _ _ cExprs, _ => [cExprs]
            | .lit, .lit val ty => [[.literal (ty.clean val).val]]
            | .var vn false, .var _ _ => [[.localVar vn], [.param vn]]
            | .var vn true, .var _ ty =>
                [[cleanVerityExpr ty (.localVar vn)], [cleanVerityExpr ty (.param vn)]]
            | .env, .env v => [[solEnvVarToVerityExpr v]]
            | .erc7201Root, .erc7201Root sc _ => [[.literal sc.val]]
            | .topSlot, .topSlot sc _ => [[.literal sc.val]]
            | .mapIndex _ _ slotTmp _, _ => [[.localVar slotTmp]]
            | .unOpCheckedNeg _ destTmp, _ => [[.localVar destTmp]]
            | .binOpCheckedArith _ _ destTmp _, _ => [[.localVar destTmp]]
            | .binOpShortCircuit _ _ destTmp, _ => [[.localVar destTmp]]
            | .condBranch _ _ _ destTmp, _ => [[.localVar destTmp]]
            | .withDeadTempLet tmpName _ _, _ => [[.localVar tmpName]]
            | _, _ => []
          let okExprStmt :=
            anyList vExprsCands fun vExprs =>
              verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                e vStmts vExprs true exprCert
          if okExprStmt then some lmapIn else none
      | _ => none
  | .returnEmptyStop =>
      match sStmts, vStmts with
      | [.returnStmts []], [.stop] => some lmapIn
      | _, _ => none
  | .returnEmptyValues =>
      match sStmts, vStmts with
      | [.returnStmts []], [.returnValues []] => some lmapIn
      | _, _ => none
  | .returnSingle valCert =>
      match sStmts with
      | [.returnStmts [e]] =>
          if decide (1 ≤ vStmts.length) then
            let vPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.return vExpr] =>
                if verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                    e vPre [vExpr] false valCert then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .returnSingleValues valCert =>
      match sStmts with
      | [.returnStmts [e]] =>
          if decide (1 ≤ vStmts.length) then
            let vPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.returnValues [vExpr]] =>
                if verifyExprCoreWithFields fields c errs rawField inUnchecked lmapIn fuel
                    e vPre [vExpr] false valCert then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .returnMultiValues valCerts =>
      match sStmts with
      | [.returnStmts es] =>
          if decide (1 ≤ vStmts.length) then
            let vPre := vStmts.take (vStmts.length - 1)
            match vStmts.drop (vStmts.length - 1) with
            | [.returnValues vExprs] =>
                if checkExprCertListExplicit fields c errs rawField inUnchecked lmapIn fuel
                    es vPre vExprs valCerts then
                  some lmapIn
                else
                  none
            | _ => none
          else
            none
      | _ => none
  | .modifierWrap prefixCert innerCert suffixCert =>
      match fuel, innerBody with
      | fuel' + 1, some ib =>
          match splitAtPlaceholder sStmts with
          | none => none
          | some (modPrefix, modSuffix) =>
              if !stmtListHasPlaceholder modPrefix && !stmtListHasPlaceholder modSuffix then
                findSomeUpTo vStmts.length fun i =>
                  let vPrefix := vStmts.take i
                  let vRem := vStmts.drop i
                  match verifyStmtCertWithFields fields c errs rawField inUnchecked none
                      lmapIn fuel modPrefix vPrefix prefixCert with
                  | none => none
                  | some lmapMid1 =>
                      findSomeUpTo vRem.length fun j =>
                        let vInner := vRem.take j
                        let vSuffix := vRem.drop j
                        match verifyStmtCertWithFields fields c errs rawField inUnchecked none
                            lmapMid1 fuel' ib vInner innerCert with
                        | none => none
                        | some lmapMid2 =>
                            verifyStmtCertWithFields fields c errs rawField inUnchecked none
                              lmapMid2 fuel modSuffix vSuffix suffixCert
              else
                none
      | _, _ => none
  | .deadTempLet tmpName rhs rest =>
      match vStmts with
      | (.letVar tn rhs') :: vRest =>
          if tn == tmpName && exprEq rhs' rhs &&
              lmapIn.disjointTarget tmpName && exprAlwaysEvaluates rhs then
            verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
              lmapIn fuel sStmts vRest rest
          else
            none
      | _ => none
  | .deadTempAssign tmpName rhs rest =>
      match vStmts with
      | (.assignVar tn rhs') :: vRest =>
          if tn == tmpName && exprEq rhs' rhs &&
              lmapIn.disjointTarget tmpName && exprAlwaysEvaluates rhs then
            verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
              lmapIn fuel sStmts vRest rest
          else
            none
      | _ => none
  | .assumedStmt tag argCerts outLocalMap vBody =>
      -- CRITICAL ANTI-CHEATING INVARIANT: ONLY `[SolStmt.assumedStmt ...]` can match!
      match sStmts with
      | [.assumedStmt tag' args _] =>
          if tag == tag' && tag.status == .assumed &&
              decide (vBody.length ≤ vStmts.length) then
            let splitIdx := vStmts.length - vBody.length
            if stmtListEq (vStmts.drop splitIdx) vBody &&
                (verifyExprCertListWithFields fields c errs rawField inUnchecked lmapIn fuel
                  args (vStmts.take splitIdx) argCerts).isSome then
              some outLocalMap
            else
              none
          else
            none
      | _ => none
  | .inlinedVoidCall inner =>
      match sStmts with
      | [.exprStmt (.internalCall f args [])] =>
          if !inUnchecked && decide (0 < fuel) then
            match c.findFn? f with
            | some fn =>
                if Inline.inlineVoidOk fn then
                  match Inline.paramSubstOf fn.params args with
                  | some σ =>
                      match Inline.substStmts σ fn.body with
                      | some body' =>
                          verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody
                            lmapIn fuel body' vStmts inner
                      | none => none
                  | none => none
                else
                  none
            | none => none
          else
            none
      | _ => none

end

/-- Single-word `ExprCert` validator with explicit `fields`. -/
@[inline] def verifyExprCertWithFields (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String)
    (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (sExpr : SolExpr) (vPre : List Stmt) (vExpr : Expr) (cert : ExprCert) : Bool :=
  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sExpr vPre [vExpr] false cert

/-- Multi-word `ExprCert` validator with explicit `fields`. -/
@[inline] def verifyExprMultiCertWithFields (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String)
    (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (sExpr : SolExpr) (vPre : List Stmt) (vExprs : List Expr) (cert : ExprCert) : Bool :=
  verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sExpr vPre vExprs true cert

/-- Canonical 9-argument single-word `ExprCert` validator. -/
def verifyExprCert (c : SolContract) (rawField : String) (inUnchecked : Bool)
    (lmap : LocalBindings) (fuel : Nat) (sExpr : SolExpr) (vPre : List Stmt)
    (vExpr : Expr) (cert : ExprCert) : Bool :=
  verifyExprCertWithFields [] c c.errors rawField inUnchecked lmap fuel sExpr vPre vExpr cert

/-- Canonical 9-argument multi-word `ExprCert` validator. -/
def verifyExprMultiCert (c : SolContract) (rawField : String) (inUnchecked : Bool)
    (lmap : LocalBindings) (fuel : Nat) (sExpr : SolExpr) (vPre : List Stmt)
    (vExprs : List Expr) (cert : ExprCert) : Bool :=
  verifyExprMultiCertWithFields [] c c.errors rawField inUnchecked lmap fuel sExpr vPre vExprs cert

/-- Canonical expression-list `ExprCertList` validator. -/
def verifyExprCertList (c : SolContract) (rawField : String) (inUnchecked : Bool)
    (lmap : LocalBindings) (fuel : Nat) (es : List SolExpr) (vArgsPre : List Stmt)
    (certs : ExprCertList) : Option (List Expr) :=
  verifyExprCertListWithFields [] c c.errors rawField inUnchecked lmap fuel es vArgsPre certs

/-- Canonical 9-argument `StmtCert` validator. -/
def verifyStmtCert (c : SolContract) (rawField : String) (inUnchecked : Bool)
    (innerBody : Option (List SolStmt)) (lmapIn : LocalBindings) (fuel : Nat)
    (sStmts : List SolStmt) (vStmts : List Stmt) (cert : StmtCert) : Option LocalBindings :=
  verifyStmtCertWithFields [] c c.errors rawField inUnchecked innerBody lmapIn fuel sStmts vStmts cert

/-! ## 6. Function & Contract Certificate Validation (`verifyFnCert`, `verifySolAstCert`) -/

mutual
def certUsesRawStorageExpr : ExprCert → Bool
  | .storageReadUnpacked _ _ | .storageReadPacked _ _ => true
  | .lit | .var _ _ | .immutable _ | .env | .erc7201Root | .topSlot
  | .directStorageRead _ => false
  | .structFieldSlot b _ => certUsesRawStorageExpr b
  | .mapIndex b k _ _ => certUsesRawStorageExpr b || certUsesRawStorageExpr k
  | .unOpPure a | .unOpCheckedNeg a _ | .castScalar a | .castEnum a _
  | .withDeadTempLet _ _ a | .inlinedCall a | .cleaned _ a => certUsesRawStorageExpr a
  | .binOpPure l r | .binOpCheckedArith l r _ _ | .binOpShortCircuit l r _ =>
      certUsesRawStorageExpr l || certUsesRawStorageExpr r
  | .condPure c t e | .condBranch c t e _ =>
      certUsesRawStorageExpr c || certUsesRawStorageExpr t || certUsesRawStorageExpr e
  | .internalCall args _ _ body =>
      certUsesRawStorageExprList args || certUsesRawStorageStmt body
  | .assumedExpr _ args _ _ => certUsesRawStorageExprList args

def certUsesRawStorageExprList : ExprCertList → Bool
  | .nil => false
  | .cons hd tl => certUsesRawStorageExpr hd || certUsesRawStorageExprList tl

def certUsesRawStorageStmt : StmtCert → Bool
  | .storageWriteUnpacked _ _ | .storageWritePacked _ _ _ _ _ => true
  | .directStorageWrite _ v => certUsesRawStorageExpr v
  | .nil | .skip | .declLocalNone _ | .returnEmptyStop | .returnEmptyValues | .revertEmpty => false
  | .seq a b => certUsesRawStorageStmt a || certUsesRawStorageStmt b
  | .block i | .uncheckedBlock i | .deadTempLet _ _ i | .deadTempAssign _ _ i
  | .inlinedVoidCall i =>
      certUsesRawStorageStmt i
  | .declLocalSome _ e | .assignLocal _ e | .assignTuple _ e
  | .reqString e | .reqEmptyIte e | .assertStmt e | .exprStmt e
  | .returnSingle e | .returnSingleValues e => certUsesRawStorageExpr e
  | .ifStmt c t e =>
      certUsesRawStorageExpr c || certUsesRawStorageStmt t || certUsesRawStorageStmt e
  | .reqErrorIte c args | .reqErrorDirect c args =>
      certUsesRawStorageExpr c || certUsesRawStorageExprList args
  | .revertError args | .emitEvent args | .returnMultiValues args
  | .assumedStmt _ args _ _ => certUsesRawStorageExprList args
  | .modifierWrap p i s =>
      certUsesRawStorageStmt p || certUsesRawStorageStmt i || certUsesRawStorageStmt s
end

/-- Decidable check for `DynamicAbi.ScalarHeadParamType`. -/
def scalarHeadParamTypeBool : ParamType → Bool
  | .uint256 | .int256 | .uint8 | .uint16 | .uintN _ | .intN _
  | .bytesN _ | .address | .bool | .bytes32 => true
  | .newtypeOf _ _ | .adt _ _ | .string | .tuple _ | .array _ | .fixedArray _ _ | .bytes => false

theorem scalarHeadParamTypeBool_sound (ty : ParamType)
    (h : scalarHeadParamTypeBool ty = true) :
    DynamicAbi.ScalarHeadParamType ty := by
  cases ty <;> first | trivial | cases h

/- Syntactic check that every core `.returnStmts vals` inside `s` / `ss` has arity matching
   `retTys` and each returned expression is already cleaned for its return `SolType`. -/
mutual
def stmtReturnArityAndCleanOk (retTys : List SolType) : SolStmt → Bool
  | .returnStmts vals =>
      vals.length == retTys.length &&
      (retTys.zip vals).all fun (ty, e) => solExprAlwaysCleanFor ty e
  | .block ss | .uncheckedBlock ss => stmtListReturnArityAndCleanOk retTys ss
  | .ifStmt _ t e =>
      stmtListReturnArityAndCleanOk retTys t && stmtListReturnArityAndCleanOk retTys e
  | _ => true

def stmtListReturnArityAndCleanOk (retTys : List SolType) : List SolStmt → Bool
  | [] => true
  | s :: rest => stmtReturnArityAndCleanOk retTys s && stmtListReturnArityAndCleanOk retTys rest
end

/- Syntactic check that `ss` cannot terminate with `.cont` (every path executes
   `returnStmts` or `revertError`). -/
mutual
def stmtAlwaysExits : SolStmt → Bool
  | .returnStmts _ | .revertError _ _ => true
  | .block ss | .uncheckedBlock ss => stmtListAlwaysExits ss
  | .ifStmt _ t e => stmtListAlwaysExits t && stmtListAlwaysExits e
  | _ => false

def stmtListAlwaysExits : List SolStmt → Bool
  | [] => false
  | s :: rest => stmtAlwaysExits s || stmtListAlwaysExits rest
end

/-- Check that `solParams` has no duplicate non-empty names. -/
def noDupNonEmptySolParams : List SolParam → Bool
  | [] => true
  | p :: ps =>
      (p.name.isEmpty || ps.all (fun q => q.name.isEmpty || q.name != p.name)) &&
      noDupNonEmptySolParams ps

/-- Front-to-back parameter bindings matching `CertGen.generateFnCert`. -/
def expectedParamBindings : List SolParam → List String → LocalBindings
  | [], _ => []
  | _, [] => []
  | p :: ps, vName :: vNames =>
      if p.name.isEmpty then
        expectedParamBindings ps vNames
      else
        (p.name, vName) :: expectedParamBindings ps vNames

/-- Deduplicate `AssumedTag`s while preserving first-seen order (mirrors `CertGen.dedupAssumedTags`). -/
def dedupAssumedTags (tags : List AssumedTag) : List AssumedTag :=
  tags.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []

/-! ### Entry Prologue of Imported Bodies

`solidity_import` starts a function body with the free-memory-pointer store `mstore(64, 128)`
and one calldata range check `if calldataload(4 + 32 * i) < bound {} else revert(0, 0)` per
narrow parameter `i`. Under the entry hypotheses of the soundness theorem (`paramsInRange` and
the argument/calldata alignment) every check passes and the store only touches memory, which
`SolStateRefinesDenote` does not constrain, so the checker drops them. -/

/-- `bound` exceeds every word in range of `ty`. -/
def rangeBoundOk : SolType → Nat → Bool
  | .uintN bits, bound => decide (2 ^ bits ≤ bound)
  | .address, bound => decide (2 ^ 160 ≤ bound)
  | .bool, bound => decide (2 ≤ bound)
  | .udvt _ u, bound => rangeBoundOk u bound
  | _, _ => false

theorem rangeBoundOk_sound {ty : SolType} {bound : Nat} (h : rangeBoundOk ty bound = true)
    {w : Word} (hIn : ty.inRange w = true) : w.val < bound := by
  induction ty with
  | uintN bits =>
      simp only [rangeBoundOk, decide_eq_true_eq] at h
      simp only [SolType.inRange, decide_eq_true_eq] at hIn
      omega
  | address =>
      simp only [rangeBoundOk, decide_eq_true_eq] at h
      simp only [SolType.inRange, decide_eq_true_eq] at hIn
      omega
  | bool =>
      simp only [rangeBoundOk, decide_eq_true_eq] at h
      simp only [SolType.inRange, decide_eq_true_eq] at hIn
      omega
  | udvt _ u ih => exact ih h hIn
  | intN _ | bytesN _ | enumTy _ | storagePtr _ | opaqueDynamic _ => cases h

theorem rangeBoundOk_pos {ty : SolType} {bound : Nat} (h : rangeBoundOk ty bound = true) :
    0 < bound := by
  induction ty with
  | uintN bits =>
      simp only [rangeBoundOk, decide_eq_true_eq] at h
      exact Nat.lt_of_lt_of_le (Nat.two_pow_pos bits) h
  | address => simp only [rangeBoundOk, decide_eq_true_eq] at h; omega
  | bool => simp only [rangeBoundOk, decide_eq_true_eq] at h; omega
  | udvt _ u ih => exact ih h
  | intN _ | bytesN _ | enumTy _ | storagePtr _ | opaqueDynamic _ => cases h

/-- One importer calldata range check of parameter `(off - 4) / 32`. -/
def isParamRangeCheck (params : List SolParam) : Stmt → Bool
  | .ite (.lt (.calldataload (.literal off)) (.literal bound)) [] [.revertEmpty] =>
      decide (4 ≤ off) && decide (off < 2 ^ 256) && (off - 4) % 32 == 0 &&
      decide (bound < 2 ^ 256) &&
      match params[(off - 4) / 32]? with
      | some p => rangeBoundOk p.ty bound
      | none => false
  | _ => false

/-- Drop the leading parameter range checks. -/
def stripParamRangeChecks (params : List SolParam) : List Stmt → List Stmt
  | [] => []
  | s :: rest => if isParamRangeCheck params s then stripParamRangeChecks params rest else s :: rest

/-- The free-memory-pointer initialisation `mstore(64, 128)`. -/
def isFreePointerInit : Stmt → Bool
  | .mstore (.literal 64) (.literal 128) => true
  | _ => false

/-- Drop the importer's entry prologue: an optional free-memory-pointer store, then the
    parameter range checks. -/
def stripEntryPrologue (params : List SolParam) : List Stmt → List Stmt
  | s :: rest =>
      if isFreePointerInit s then stripParamRangeChecks params rest
      else stripParamRangeChecks params (s :: rest)
  | [] => []

/-- The model body after the call-value guard (or its absence) and the optional entry prologue.
    `none` when the certificate's call-value mode does not fit the two functions. -/
def entryCoreBody (fc : FnCert) (fn : SolFunction) (fnSpec : FunctionSpec) :
    Option (List Stmt) :=
  let afterGuard? : Option (List Stmt) :=
    if fc.hasNonpayableGuard then
      if !fn.isPayable then
        match fnSpec.body with
        | g :: rest => if stmtEq g nonpayableGuardStmt then some rest else none
        | [] => none
      else
        none
    else if fn.isPayable then
      some fnSpec.body
    else if fc.callvalueInDispatcher && !fnSpec.isPayable then
      some fnSpec.body
    else
      none
  afterGuard?.map fun body => if fc.entryPrologue then stripEntryPrologue fn.params body else body

/-- The SolAST function the certificate is checked against: `fn` itself, or `fn` with the
    parameters `fc.rawParams` read raw (`Retype`), when that transformation applies. -/
def retypedFn (fc : FnCert) (fn : SolFunction) : Option SolFunction :=
  if fc.rawParams.isEmpty && !fc.foldSlots then some fn
  else if fn.modifiers.isEmpty && Retype.freshNames fn.params then
    (Retype.retypeStmts (Retype.rawParamsOf fc.rawParams fn.params) fn.body).map
      fun b => { fn with body := b }
  else none

/-- Function-level checks against a given SolAST function and model function. -/
def verifyFnCertCore (c : SolContract) (model : CompilationModel) (fc : FnCert)
    (fn : SolFunction) (fnSpec : FunctionSpec) : Bool :=
      let fields := Denote.effectiveFields model
      let vParams := fnSpec.bindingParams
      let vParamNames := vParams.map (·.name)
      let bodyTags := collectAssumedTagsStmt fc.bodyCert
      -- 1 & 2. Error table alignment: checked per referenced error at each use site
      -- (`errorTableAgreesAt`), against `model.errors`
      -- 3. Raw storage carrier check
      (!certUsesRawStorageStmt fc.bodyCert || hasRawStorageFieldBool fields fc.rawStorageField) &&
      -- 4. Positive fuel
      decide (0 < fc.fuel) &&
      -- 5. Machine-checked trust manifest
      (fc.assumedTags == bodyTags || fc.assumedTags == dedupAssumedTags bodyTags) &&
      fc.assumedTags.all (fun tag => tag.status == .assumed) &&
      -- 6. Call-value guard alignment and entry prologue
      (match entryCoreBody fc fn fnSpec with
       | none => false
       | some bodyAfterGuard =>
           -- 7. Parameter binding & ABI alignment
           vParams.length == fn.params.length &&
           vParams.all (fun p => scalarHeadParamTypeBool p.ty) &&
           listNoDupStrings vParamNames &&
           noDupNonEmptySolParams fn.params &&
           fn.returns.all (·.name.isEmpty) &&
           (fc.paramBindings == expectedParamBindings fn.params vParamNames ||
            fc.paramBindings == LocalBindings.buildParamsBindings [] fn.params vParamNames) &&
           LocalBindings.injectiveOn fc.paramBindings &&
           -- 8. Modifier preparation & body slice verification
           match prepareModifiedBody c fn.modifiers fn.body with
           | none => false
           | some (outerStmts, innerBody?) =>
               let retTys := fn.returns.map (·.ty)
               let retOk :=
                 stmtListReturnArityAndCleanOk retTys outerStmts &&
                 (match innerBody? with
                  | none => true
                  | some ib => stmtListReturnArityAndCleanOk retTys ib)
               let directExitOk : Bool :=
                 retOk &&
                 (stmtListAlwaysExits outerStmts ||
                   (match innerBody? with
                    | some ib => stmtListAlwaysExits ib &&
                        (match splitAtPlaceholder outerStmts with
                         | some _ => true | none => false)
                    | none => false)) &&
                 (verifyStmtCertWithFields fields c model.errors fc.rawStorageField false innerBody?
                   fc.paramBindings fc.fuel outerStmts bodyAfterGuard fc.bodyCert).isSome
               let voidFallthroughOk : Bool :=
                 fn.returns.isEmpty &&
                 retOk &&
                 decide (1 ≤ bodyAfterGuard.length) &&
                 (let vCore := bodyAfterGuard.take (bodyAfterGuard.length - 1)
                  match bodyAfterGuard.drop (bodyAfterGuard.length - 1) with
                  | [.stop] | [.returnValues []] =>
                      (verifyStmtCertWithFields fields c model.errors fc.rawStorageField false innerBody?
                        fc.paramBindings fc.fuel outerStmts vCore fc.bodyCert).isSome
                  | _ => false)
               directExitOk || voidFallthroughOk)

/-- Function-level certificate validator (`verifyFnCert`). -/
def verifyFnCert (c : SolContract) (model : CompilationModel) (fc : FnCert) : Bool :=
  match c.findFn? fc.fnName, model.functions.find? (·.name == fc.fnName) with
  | some fn, some fnSpec =>
      match retypedFn fc fn with
      | some fn' => verifyFnCertCore c model fc fn' fnSpec
      | none => false
  | _, _ => false

/-- Contract-level certificate validator (`verifySolAstCert`). -/
def verifySolAstCert (c : SolContract) (model : CompilationModel) (cert : ContractCert) : Bool :=
  cert.contractName == c.name &&
  cert.solcVersion == c.solcVersion &&
  cert.fnCerts.all (verifyFnCert c model)

end Compiler.Proofs.SolidityImport.SolAST.CertChecker
