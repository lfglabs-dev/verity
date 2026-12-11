-- Generic library content. See README.md, section "v8 layer".
import VscExt.SignedCore
import VeritySolidCore.Direct.Bytes.ModSliceSound
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelay

/-!
# Void external call with 2 signed `intN` arguments (`VscExt.SignedExtCall`)

Proves byte-level soundness (**R3c**) for:
* **`stmtOKN_extCallVoidInt2`**: `tryExternalCall .call target (encode .withSelector (some sel) [] [.int256, .int256] [v0, v1]) 0 none false true [] [] .skip []`
  against the 21-statement Verity via-IR lowering (`allocBlock 64` + `signextend` stores + `allocBlock 96`
  + selector store + 2-word `forEach` copy + `solidityExtCodeSize` check + `yulMemoryCall` + `revertReturndata`),
  bumping `cap` to `cap + 160` (`cap + 160 ≤ yulMemoryCallRangeLimit`);
* **`stmtOKN_callVoidInt2[_raw]`**: internal helper `fn(address, intN, intN)` whose body cleans up both
  signed parameters (`intCleanup N`) and executes `extCallVoidInt2Stmt`.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## Model and SolidCore shapes for void 2-`intN` external calls -/

/-- Exact SolidCore `tryExternalCall` statement with selector `sel` and 2 `int256` arguments. -/
def extCallVoidInt2Stmt (cTarget c0 c1 : String) (sel : Nat) : CStmt :=
  .tryExternalCall .call (.var cTarget)
    (.encode .withSelector (some (.word sel)) [] [.int256, .int256] [.var c0, .var c1])
    (.word 0) none false true [] [] .skip []

/-- Exact SolidCore body of an internal helper `fn(address t, intN a, intN b)` forwarding to `extCallVoidInt2Stmt`. -/
def callVoidInt2Body (pT p0 p1 : String) (N sel : Nat) : CStmt :=
  .block [
    .skip,
    .assign (.var p0) (.castOp .intCleanup N (.var p0)),
    .assign (.var p1) (.castOp .intCleanup N (.var p1)),
    .block [extCallVoidInt2Stmt pT p0 p1 sel]
  ]

/-- Check that `G` is a void helper `fn(address, intN, intN)` executing `extCallVoidInt2Stmt`. -/
def isCallVoidInt2Fn (N sel : Nat) (G : InternalFunction) : Bool :=
  match G.params, G.returns, G.body with
  | [pT, p0, p1], [],
    .block [
      .skip,
      .assign (.var a0) (.castOp .intCleanup N1 (.var a0')),
      .assign (.var a1) (.castOp .intCleanup N2 (.var a1')),
      .block [.tryExternalCall .call (.var cT)
        (.encode .withSelector (some (.word sel')) [] [.int256, .int256] [.var c0, .var c1])
        (.word 0) none false true [] [] .skip []]
    ] =>
      match pT.ty, p0.ty, p1.ty with
      | .address, .int256, .int256 =>
          decide (0 < N ∧ N < 256 ∧ N % 8 = 0 ∧ sel < 2 ^ 32) &&
          !pT.isStorageRef && !p0.isStorageRef && !p1.isStorageRef &&
          decide ([pT.name, p0.name, p1.name].Nodup) &&
          a0 == p0.name && a0' == p0.name && a1 == p1.name && a1' == p1.name &&
          cT == pT.name && c0 == p0.name && c1 == p1.name && N1 == N && N2 == N && sel' == sel
      | _, _, _ => false
  | _, _, _ => false

/-- Parsed 21-statement model lowering of `extCallVoidInt2Stmt`. -/
structure ExtCallInt2M where
  p1 : String
  q1 : String
  srcV : String
  p2 : String
  q2 : String
  iv : String
  ptrV : String
  lenV : String
  rCode : String
  rOk : String
  mTarget : String
  m0 : String
  m1 : String

def ExtCallInt2M.wr (s : ExtCallInt2M) : List String :=
  [s.p1, s.q1, s.srcV, s.p2, s.q2, s.iv, s.ptrV, s.lenV, s.rCode, s.rOk]

def ExtCallInt2M.sizeExpr96 : Compiler.CompilationModel.Expr :=
  .add (.literal 32) (.mul (.div (.add (.literal 64) (.literal 31)) (.literal 32)) (.literal 32))

def ExtCallInt2M.prefixStmts (N sel : Nat) (s : ExtCallInt2M) : List VeritySolidCore.Direct.MStmt :=
  allocBlock s.p1 s.q1 (.literal 64) ++
  [.mstore (.add (.localVar s.p1) (.literal 0)) (.signextend (.literal (N / 8 - 1)) (.localVar s.m0)),
   .mstore (.add (.localVar s.p1) (.literal 32)) (.signextend (.literal (N / 8 - 1)) (.localVar s.m1)),
   .letVar s.srcV (.localVar s.p1)] ++
  allocBlock s.p2 s.q2 ExtCallInt2M.sizeExpr96 ++
  [.mstore (.localVar s.p2) (.literal sel),
   .forEach s.iv (.div (.add (.literal 64) (.literal 31)) (.literal 32))
     (wordCopyAdd32Body s.iv s.srcV s.p2),
   .letVar s.ptrV (.add (.localVar s.p2) (.literal 28)),
   .letVar s.lenV (.add (.literal 64) (.literal 4))]

def ExtCallInt2M.tailStmts (s : ExtCallInt2M) : List VeritySolidCore.Direct.MStmt :=
  [.ecm (Compiler.ECM.SolidityExtCodeSize.module s.rCode) [.localVar s.mTarget],
   .ite (.eq (.localVar s.rCode) (.literal 0)) [.revertEmpty] [],
   .ecm (Compiler.ECM.YulMemoryCall.module false s.rOk)
     [.localVar s.mTarget, .localVar s.ptrV, .localVar s.lenV, .literal 0, .literal 0],
   .ite (.eq (.localVar s.rOk) (.literal 0)) [.revertReturndata] []]

def ExtCallInt2M.stmts (N sel : Nat) (s : ExtCallInt2M) : List VeritySolidCore.Direct.MStmt :=
  s.prefixStmts N sel ++ s.tailStmts

private def isAllocBlock64 (p q : String) : List VeritySolidCore.Direct.MStmt → Bool
  | [.letVar p1 (.mload (.literal 64)),
     .letVar q1 (.add (.localVar p2) (.literal 64)),
     .ite (.le (.localVar q2) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
     .ite (.ge (.localVar q3) (.localVar p3)) [] [.panicCode (.literal 65)],
     .mstore (.literal 64) (.localVar q4)] =>
      p1 == p && q1 == q && p2 == p && q2 == q && q3 == q && p3 == p && q4 == q
  | _ => false

private def isAllocBlock96 (p q : String) : List VeritySolidCore.Direct.MStmt → Bool
  | [.letVar p1 (.mload (.literal 64)),
     .letVar q1 (.add (.localVar p2)
       (.add (.literal 32) (.mul (.div (.add (.literal 64) (.literal 31)) (.literal 32)) (.literal 32)))),
     .ite (.le (.localVar q2) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
     .ite (.ge (.localVar q3) (.localVar p3)) [] [.panicCode (.literal 65)],
     .mstore (.literal 64) (.localVar q4)] =>
      p1 == p && q1 == q && p2 == p && q2 == q && q3 == q && p3 == p && q4 == q
  | _ => false

private def isWordCopyAdd32 (iv srcV dstV : String) : List VeritySolidCore.Direct.MStmt → Bool
  | [.mstore (.add (.add (.localVar d1) (.literal 32)) (.mul (.localVar i1) (.literal 32)))
      (.mload (.add (.localVar s1) (.mul (.localVar i2) (.literal 32))))] =>
      d1 == dstV && i1 == iv && s1 == srcV && i2 == iv
  | _ => false

private def isExtCodeSizeMod (r : String) (m : Compiler.ECM.ExternalCallModule) : Bool :=
  match m.byteTransport with
  | some (.extCodeSize r') => r' == r && (m == Compiler.ECM.SolidityExtCodeSize.module r)
  | _ => false

private def isYulMemCallMod (r : String) (m : Compiler.ECM.ExternalCallModule) : Bool :=
  match m.byteTransport with
  | some (.yulMemoryCall false r') => r' == r && (m == Compiler.ECM.YulMemoryCall.module false r)
  | _ => false

private def matchPre1? (N : Nat) : List VeritySolidCore.Direct.MStmt → Option (String × String × String × String × String)
  | [s0, s1, s2, s3, s4,
     .mstore (.add (.localVar p1a) (.literal 0)) (.signextend (.literal b0) (.localVar m0)),
     .mstore (.add (.localVar p1b) (.literal 32)) (.signextend (.literal b1) (.localVar m1)),
     .letVar srcV (.localVar p1c)] =>
      match s0, s1 with
      | .letVar p1 _, .letVar q1 _ =>
          if isAllocBlock64 p1 q1 [s0, s1, s2, s3, s4] &&
              p1a == p1 && p1b == p1 && p1c == p1 && b0 == N / 8 - 1 && b1 == N / 8 - 1 then
            some (p1, q1, srcV, m0, m1)
          else none
      | _, _ => none
  | _ => none

private def matchPre2? (sel : Nat) (srcV : String) : List VeritySolidCore.Direct.MStmt → Option (String × String × String × String × String)
  | [s8, s9, s10, s11, s12,
     .mstore (.localVar p2a) (.literal sel'),
     .forEach iv (.div (.add (.literal 64) (.literal 31)) (.literal 32)) body,
     .letVar ptrV (.add (.localVar p2b) (.literal 28)),
     .letVar lenV (.add (.literal 64) (.literal 4))] =>
      match s8, s9 with
      | .letVar p2 _, .letVar q2 _ =>
          if isAllocBlock96 p2 q2 [s8, s9, s10, s11, s12] &&
              p2a == p2 && sel' == sel && isWordCopyAdd32 iv srcV p2 body && p2b == p2 then
            some (p2, q2, iv, ptrV, lenV)
          else none
      | _, _ => none
  | _ => none

private def matchTail? (ptrV lenV : String) : List VeritySolidCore.Direct.MStmt → Option (String × String × String)
  | [.ecm mCode [.localVar mTarget],
     .ite (.eq (.localVar rCode) (.literal 0)) [.revertEmpty] [],
     .ecm mCall [.localVar mTarget2, .localVar ptrV2, .localVar lenV2, .literal 0, .literal 0],
     .ite (.eq (.localVar rOk) (.literal 0)) [.revertReturndata] []] =>
      if isExtCodeSizeMod rCode mCode && isYulMemCallMod rOk mCall &&
          mTarget2 == mTarget && ptrV2 == ptrV && lenV2 == lenV then
        some (rCode, rOk, mTarget)
      else none
  | _ => none

/-- Match the 21-statement model lowering of a void 2-`intN` external call. -/
def matchExtCallInt2M? (N sel : Nat) (ms : List VeritySolidCore.Direct.MStmt) : Option ExtCallInt2M :=
  if decide (0 < N ∧ N < 256 ∧ N % 8 = 0 ∧ sel < 2 ^ 32) then
    match matchPre1? N (ms.take 8) with
    | some (p1, q1, srcV, m0, m1) =>
        match matchPre2? sel srcV ((ms.drop 8).take 9) with
        | some (p2, q2, iv, ptrV, lenV) =>
            match matchTail? ptrV lenV (ms.drop 17) with
            | some (rCode, rOk, mTarget) =>
                let s : ExtCallInt2M := ⟨p1, q1, srcV, p2, q2, iv, ptrV, lenV, rCode, rOk, mTarget, m0, m1⟩
                if decide s.wr.Nodup && !s.wr.contains mTarget && !s.wr.contains m0 && !s.wr.contains m1 then
                  some s
                else none
            | none => none
        | none => none
    | none => none
  else none

private theorem execStmt_extCodeSize_eq {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {r : String} {m : Compiler.ECM.ExternalCallModule} {args : List Compiler.CompilationModel.Expr}
    (h : isExtCodeSizeMod r m = true) :
    execStmt oracle fields d (.ecm m args) = execStmt oracle fields d (.ecm (Compiler.ECM.SolidityExtCodeSize.module r) args) := by
  unfold isExtCodeSizeMod at h; split at h; swap; cases h
  rename_i r' hbt; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨hrr, hEq⟩ := h; rw [hrr] at hbt
  have hRefl : (Compiler.ECM.SolidityExtCodeSize.module r == Compiler.ECM.SolidityExtCodeSize.module r) = true := by
    simp [Compiler.ECM.SolidityExtCodeSize.module, BEq.beq, List.beq]
    exact ⟨by show (Compiler.ECM.ByteTransport.extCodeSize r == Compiler.ECM.ByteTransport.extCodeSize r) = true; simp [BEq.beq],
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold execStmt; rw [hbt]
  change (match executeByteExtCodeSize oracle fields d m r args with | .ok o => o | .error _ => .revert) =
    (match executeByteExtCodeSize oracle fields d (Compiler.ECM.SolidityExtCodeSize.module r) r args with | .ok o => o | .error _ => .revert)
  simp only [executeByteExtCodeSize, hEq, hRefl, ↓reduceIte]

private theorem execStmt_yulMemCall_eq {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {r : String} {m : Compiler.ECM.ExternalCallModule} {args : List Compiler.CompilationModel.Expr}
    (h : isYulMemCallMod r m = true) :
    execStmt oracle fields d (.ecm m args) = execStmt oracle fields d (.ecm (Compiler.ECM.YulMemoryCall.module false r) args) := by
  unfold isYulMemCallMod at h; split at h; swap; cases h
  rename_i r' hbt; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨hrr, hEq⟩ := h; rw [hrr] at hbt
  have hRefl : (Compiler.ECM.YulMemoryCall.module false r == Compiler.ECM.YulMemoryCall.module false r) = true := by
    simp [Compiler.ECM.YulMemoryCall.module, BEq.beq, List.beq]
    exact ⟨by show (Compiler.ECM.ByteTransport.yulMemoryCall false r == Compiler.ECM.ByteTransport.yulMemoryCall false r) = true; simp [BEq.beq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold execStmt; rw [hbt]
  change (match executeByteYulMemoryCall oracle fields d m false r args with | .ok (o, _) => o | .error _ => .revert) =
    (match executeByteYulMemoryCall oracle fields d (Compiler.ECM.YulMemoryCall.module false r) false r args with | .ok (o, _) => o | .error _ => .revert)
  simp only [executeByteYulMemoryCall, hEq, hRefl, ↓reduceIte]

private theorem isAllocBlock64_inv {p q : String} {xs : List VeritySolidCore.Direct.MStmt}
    (h : isAllocBlock64 p q xs = true) : xs = allocBlock p q (.literal 64) := by
  unfold isAllocBlock64 at h; split at h; swap; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl

private theorem isAllocBlock96_inv {p q : String} {xs : List VeritySolidCore.Direct.MStmt}
    (h : isAllocBlock96 p q xs = true) : xs = allocBlock p q ExtCallInt2M.sizeExpr96 := by
  unfold isAllocBlock96 at h; split at h; swap; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl

private theorem isWordCopyAdd32_inv {iv srcV dstV : String} {xs : List VeritySolidCore.Direct.MStmt}
    (h : isWordCopyAdd32 iv srcV dstV xs = true) : xs = wordCopyAdd32Body iv srcV dstV := by
  unfold isWordCopyAdd32 at h; split at h; swap; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; rfl

private theorem execStmtList_tail_ecm_eq {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {s : ExtCallInt2M} {mCode mCall : Compiler.ECM.ExternalCallModule}
    (hc1 : isExtCodeSizeMod s.rCode mCode = true) (hc2 : isYulMemCallMod s.rOk mCall = true) :
    execStmtList oracle fields d
      [.ecm mCode [.localVar s.mTarget], .ite (.eq (.localVar s.rCode) (.literal 0)) [.revertEmpty] [],
       .ecm mCall [.localVar s.mTarget, .localVar s.ptrV, .localVar s.lenV, .literal 0, .literal 0],
       .ite (.eq (.localVar s.rOk) (.literal 0)) [.revertReturndata] []] =
    execStmtList oracle fields d s.tailStmts := by
  simp only [ExtCallInt2M.tailStmts, execStmtList, execStmt_extCodeSize_eq hc1]
  cases execStmt oracle fields d (.ecm (Compiler.ECM.SolidityExtCodeSize.module s.rCode) [.localVar s.mTarget]) <;> try rfl
  rename_i d1; simp only []
  cases execStmt oracle fields d1 (.ite (.eq (.localVar s.rCode) (.literal 0)) [.revertEmpty] []) <;> try rfl
  rename_i d2; simp only [execStmt_yulMemCall_eq hc2]

private theorem matchPre1?_inv {N : Nat} {xs : List VeritySolidCore.Direct.MStmt}
    {p1 q1 srcV m0 m1 : String} (h : matchPre1? N xs = some (p1, q1, srcV, m0, m1)) :
    xs = allocBlock p1 q1 (.literal 64) ++
      [.mstore (.add (.localVar p1) (.literal 0)) (.signextend (.literal (N / 8 - 1)) (.localVar m0)),
       .mstore (.add (.localVar p1) (.literal 32)) (.signextend (.literal (N / 8 - 1)) (.localVar m1)),
       .letVar srcV (.localVar p1)] := by
  unfold matchPre1? at h; split at h; swap; cases h
  rename_i s0 s1 s2 s3 s4 p1a b0 m0' p1b b1 m1' srcV' p1c
  split at h; swap; cases h; rename_i p1' e0 q1' e1
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha1, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
  have ha1' := isAllocBlock64_inv ha1
  simp only [← ha1', List.cons_append, List.nil_append]

private theorem matchPre2?_inv {sel : Nat} {srcV : String} {xs : List VeritySolidCore.Direct.MStmt}
    {p2 q2 iv ptrV lenV : String} (h : matchPre2? sel srcV xs = some (p2, q2, iv, ptrV, lenV)) :
    xs = allocBlock p2 q2 ExtCallInt2M.sizeExpr96 ++
      [.mstore (.localVar p2) (.literal sel),
       .forEach iv (.div (.add (.literal 64) (.literal 31)) (.literal 32)) (wordCopyAdd32Body iv srcV p2),
       .letVar ptrV (.add (.localVar p2) (.literal 28)), .letVar lenV (.add (.literal 64) (.literal 4))] := by
  unfold matchPre2? at h; split at h; swap; cases h
  rename_i s8 s9 s10 s11 s12 p2a sel' iv' body ptrV' p2b lenV'
  split at h; swap; cases h; rename_i p2' e8 q2' e9
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨ha2, rfl⟩, rfl⟩, hwc⟩, rfl⟩ := hc
  have ha2' := isAllocBlock96_inv ha2; have hwc' := isWordCopyAdd32_inv hwc
  simp only [← ha2', ← hwc', List.cons_append, List.nil_append]

private theorem matchTail?_inv {ptrV lenV : String} {xs : List VeritySolidCore.Direct.MStmt}
    {rCode rOk mTarget : String} (h : matchTail? ptrV lenV xs = some (rCode, rOk, mTarget)) :
    ∀ oracle fields d, execStmtList oracle fields d xs =
      execStmtList oracle fields d
        [.ecm (Compiler.ECM.SolidityExtCodeSize.module rCode) [.localVar mTarget],
         .ite (.eq (.localVar rCode) (.literal 0)) [.revertEmpty] [],
         .ecm (Compiler.ECM.YulMemoryCall.module false rOk) [.localVar mTarget, .localVar ptrV, .localVar lenV, .literal 0, .literal 0],
         .ite (.eq (.localVar rOk) (.literal 0)) [.revertReturndata] []] := by
  unfold matchTail? at h; split at h; swap; cases h
  rename_i mCode mTarget' rCode' mCall mTarget2 ptrV2 lenV2 rOk'
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hmC, hmK⟩, h1⟩, h2⟩, h3⟩ := hc
  subst mTarget2 ptrV2 lenV2
  intro oracle fields d
  exact execStmtList_tail_ecm_eq (s := ⟨"", "", "", "", "", "", ptrV, lenV, rCode, rOk, mTarget, "", ""⟩) hmC hmK

private theorem matchExtCallInt2M?_inv {N sel : Nat} {ms : List VeritySolidCore.Direct.MStmt}
    {s : ExtCallInt2M} (hm : matchExtCallInt2M? N sel ms = some s) :
    (∀ oracle fields d, execStmtList oracle fields d ms = execStmtList oracle fields d (s.stmts N sel)) ∧
      0 < N ∧ N < 256 ∧ N % 8 = 0 ∧ sel < 2 ^ 32 ∧
      s.wr.Nodup ∧ s.mTarget ∉ s.wr ∧ s.m0 ∉ s.wr ∧ s.m1 ∉ s.wr := by
  unfold matchExtCallInt2M? at hm
  split at hm; swap; cases hm; rename_i hNsel
  cases h1 : matchPre1? N (ms.take 8) with
  | none => simp [h1] at hm
  | some v1 =>
      rcases v1 with ⟨p1, q1, srcV, m0, m1⟩; simp only [h1] at hm
      cases h2 : matchPre2? sel srcV ((ms.drop 8).take 9) with
      | none => simp [h2] at hm
      | some v2 =>
          rcases v2 with ⟨p2, q2, iv, ptrV, lenV⟩; simp only [h2] at hm
          cases h3 : matchTail? ptrV lenV (ms.drop 17) with
          | none => simp [h3] at hm
          | some v3 =>
              rcases v3 with ⟨rCode, rOk, mTarget⟩; simp only [h3] at hm
              split at hm; swap; cases hm; rename_i hc; cases hm
              simp only [decide_eq_true_eq] at hNsel
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
              obtain ⟨⟨⟨hnd, hT⟩, hm0⟩, hm1⟩ := hc
              have hp1 := matchPre1?_inv h1; have hp2 := matchPre2?_inv h2; have ht := matchTail?_inv h3
              refine ⟨fun oracle fields d => ?_, hNsel.1, hNsel.2.1, hNsel.2.2.1, hNsel.2.2.2,
                hnd, not_mem_of_contains_false hT, not_mem_of_contains_false hm0, not_mem_of_contains_false hm1⟩
              have hsplit : ms = (ms.take 8 ++ (ms.drop 8).take 9) ++ ms.drop 17 := by
                rw [List.append_assoc, show ms.drop 17 = (ms.drop 8).drop 9 by rw [List.drop_drop],
                  List.take_append_drop, List.take_append_drop]
              have hpre : ms.take 8 ++ (ms.drop 8).take 9 =
                  ExtCallInt2M.prefixStmts N sel ⟨p1, q1, srcV, p2, q2, iv, ptrV, lenV, rCode, rOk, mTarget, m0, m1⟩ := by
                rw [hp1, hp2]; simp [ExtCallInt2M.prefixStmts, List.append_assoc]
              rw [hsplit, hpre, ExtCallInt2M.stmts, Proofs.ModularCalls.execStmtList_append, Proofs.ModularCalls.execStmtList_append]
              cases execStmtList oracle fields d _ <;> try rfl
              exact ht oracle fields _

/-! ## Memory allocation & calldata bytes for 2 signed words -/

private theorem readWord_writeWord_self (m : DenoteMemory.Memory) (a : Nat) (w : DenoteMemory.Word) :
    (m.writeWord a w).readWord a = w :=
  funext fun i => DenoteMemory.Memory.readByte_writeWord_at m a w i

private theorem uint256_add_eq {a b : Nat} (h : a + b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val = a + b := by
  have humod : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  show (Verity.Core.Uint256.add (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val = a + b
  simp only [Verity.Core.Uint256.add, Verity.Core.Uint256.modulus, Verity.Core.Uint256.ofNat, humod,
    Nat.mod_eq_of_lt (show a < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 256 by omega), Nat.mod_eq_of_lt h]

private theorem exec_allocBlock_ge96 {oracle : DenoteOracle} {fields : List Field}
    {st : DenoteState} {p q : String} {sizeExpr : Compiler.CompilationModel.Expr} {fp sz : Nat}
    (hfp : (st.world.memory 64).val = fp) (hge : 96 ≤ fp) (hne : p ≠ q)
    (hsz : Denote.evalExpr oracle fields { st with bindings := bindValue st.bindings p fp } sizeExpr = some sz)
    (hlim : fp + sz < 2 ^ 64) :
    let m' := st.world.byteMemory.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + sz)))
    let st' := { st with world := st.world.installPhysicalMemory m', bindings := bindValue (bindValue st.bindings p fp) q (fp + sz) }
    execStmtList oracle fields st (allocBlock p q sizeExpr) = .continue st' ∧
      PhysicalMemory.Coherent st'.world ∧ (st'.world.memory 64).val = fp + sz ∧
      ∀ x, x < 64 ∨ 96 ≤ x → st'.world.byteMemory.readByte x = st.world.byteMemory.readByte x := by
  intro m' st'
  have humod : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  have hfp256 : fp < 2 ^ 256 := by omega
  have hsum256 : fp + sz < 2 ^ 256 := by omega
  have hle64 : Denote.boolWord (decide (fp + sz ≤ 18446744073709551615)) = 1 := by simp [Denote.boolWord, show fp + sz ≤ 18446744073709551615 by omega]
  have hgeFp : Denote.boolWord (decide (fp ≤ fp + sz)) = 1 := by simp [Denote.boolWord, show fp ≤ fp + sz by omega]
  have hadd : (Verity.Core.Uint256.ofNat fp + Verity.Core.Uint256.ofNat sz).val = fp + sz := by
    show (Verity.Core.Uint256.add (Verity.Core.Uint256.ofNat fp) (Verity.Core.Uint256.ofNat sz)).val = fp + sz
    simp only [Verity.Core.Uint256.add, Verity.Core.Uint256.modulus, Verity.Core.Uint256.ofNat, humod,
      Nat.mod_eq_of_lt hfp256, Nat.mod_eq_of_lt (show sz < 2 ^ 256 by omega), Nat.mod_eq_of_lt hsum256]
  have hcoh' : PhysicalMemory.Coherent st'.world := coherent_install st.world m'
  have hfp' : (st'.world.memory 64).val = fp + sz := by
    rw [hcoh' 64]; simp only [st', m', Verity.ContractState.installPhysicalMemory,
      readWord_writeWord_self, DenoteMemory.wordValue_valueWord,
      Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, humod, Nat.mod_eq_of_lt hsum256]
  have hfr : ∀ x, x < 64 ∨ 96 ≤ x → m'.readByte x = st.world.byteMemory.readByte x := fun x hx =>
    DenoteMemory.Memory.readByte_writeWord_outside _ 64 _ x (by omega)
  have hw64 : wordNormalize 64 = 64 := wordNormalize_eq_of_lt (by decide)
  have hwMax : wordNormalize 18446744073709551615 = 18446744073709551615 := wordNormalize_eq_of_lt (by decide)
  refine ⟨?_, hcoh', hfp', hfr⟩
  simp only [allocBlock, execStmtList, execStmt, Denote.evalExpr, hw64, hwMax, hfp, hsz,
    Option.bind_some, bind, pure, lookupValue_bindValue_eq, lookupValue_bindValue_other _ _ hne,
    hadd, hle64, hgeFp, bne_iff_ne, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
    Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, st', m']

private theorem bytesObs_sel_drop28 {m : DenoteMemory.Memory} {p sel : Nat} (hsel : sel < 2 ^ 32) :
    BytesObs (m.writeWord p (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat sel))) (p + 28)
      (wordToBytesBE 4 sel) := by
  intro i hi
  rw [Bytes.wordToBytesBE_len] at hi
  have hobs := bytesObs_writeWord m p sel (lt_trans hsel (by decide)) (28 + i) (by simp [w32_len]; omega)
  have h1 : p + 28 + i = p + (28 + i) := by omega
  rw [h1, hobs]
  simp only [w32, SolidCore.Solidity.Source.wordBytes,
    wordToBytesBE_getElem 32 sel (28 + i) (by omega), wordToBytesBE_getElem 4 sel i hi]
  congr 3; omega

private theorem bytesObs_two_words {m1 : DenoteMemory.Memory} {fp v0 v1 : Nat}
    (hv0 : v0 < 2 ^ 256) (hv1 : v1 < 2 ^ 256) :
    let m2 := m1.writeWord fp (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v0))
    let m3 := m2.writeWord (fp + 32) (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v1))
    BytesObs m3 fp (w32 v0 ++ w32 v1) := by
  intro m2 m3 i hi
  have h0 := bytesObs_writeWord m1 fp v0 hv0
  have h1 := bytesObs_writeWord m2 (fp + 32) v1 hv1
  simp only [List.length_append, w32_len] at hi
  by_cases h32 : i < 32
  · rw [List.getElem_append_left (by rw [w32_len]; exact h32),
      DenoteMemory.Memory.readByte_writeWord_outside _ (fp + 32) _ (fp + i) (.inl (by omega))]
    exact h0 i (by rw [w32_len]; exact h32)
  · have hi' : i - 32 < (w32 v1).length := by rw [w32_len]; omega
    rw [List.getElem_append_right (by rw [w32_len]; omega)]
    simp only [w32_len]
    rw [show fp + i = fp + 32 + (i - 32) by omega]
    exact h1 (i - 32) hi'

private theorem bytesObs_payload_int2 {m0 : DenoteMemory.Memory} {fp sel v0 v1 : Nat}
    (hge : 96 ≤ fp) (hfp256 : fp + 160 < 2 ^ 256) (hsel : sel < 2 ^ 32) (hv0 : v0 < 2 ^ 256) (hv1 : v1 < 2 ^ 256) :
    let m1 := m0.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + 64)))
    let m2 := m1.writeWord fp (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v0))
    let m3 := m2.writeWord (fp + 32) (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v1))
    let m4 := m3.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + 160)))
    let m5 := m4.writeWord (fp + 64) (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat sel))
    let m6 := wordCopyMem m5 fp (fp + 96) 2
    BytesObs m6 (fp + 92) (wordToBytesBE 4 sel ++ w32 v0 ++ w32 v1) ∧
    (DenoteMemory.wordValue (m6.readWord 64)).val = fp + 160 := by
  intro m1 m2 m3 m4 m5 m6
  have hobs2 : BytesObs m3 fp (w32 v0 ++ w32 v1) := bytesObs_two_words hv0 hv1
  have hobs5 : BytesObs m5 fp (w32 v0 ++ w32 v1) :=
    bytesObs_writeWord_above _ (by simp [w32_len]) (Nat.le_refl _) (bytesObs_updateFp hge hobs2)
  have hsel5 : BytesObs m5 (fp + 92) (wordToBytesBE 4 sel) := by
    simpa [show fp + 64 + 28 = fp + 92 by omega] using bytesObs_sel_drop28 (m := m4) (p := fp + 64) hsel
  have hcopy := bytesObs_wordCopyMem (m0 := m5) (src := fp) (dst := fp + 96) (n := 2) (bs := w32 v0 ++ w32 v1)
    (by simp [w32_len]) (.inl (by omega)) hobs5
  refine ⟨?_, ?_⟩
  · rw [List.append_assoc]; intro i hi
    simp only [List.length_append, Bytes.wordToBytesBE_len, w32, SolidCore.Solidity.Source.wordBytes] at hi
    by_cases h4 : i < 4
    · rw [List.getElem_append_left (by rw [Bytes.wordToBytesBE_len]; exact h4)]
      have hrb := wordCopyMem_readByte m5 fp (fp + 96) 2 (by omega) 2 (Nat.le_refl _) (fp + 92 + i)
      rw [hrb]; simp only [show ¬ (fp + 96 ≤ fp + 92 + i ∧ fp + 92 + i < fp + 96 + 32 * 2) by omega, ↓reduceIte]
      exact hsel5 i (by rw [Bytes.wordToBytesBE_len]; exact h4)
    · rw [List.getElem_append_right (by rw [Bytes.wordToBytesBE_len]; omega)]
      simp only [Bytes.wordToBytesBE_len]
      rw [show fp + 92 + i = fp + 96 + (i - 4) by omega]
      exact hcopy (i - 4) (by simp [w32, SolidCore.Solidity.Source.wordBytes, Bytes.wordToBytesBE_len]; omega)
  · have hrb : ∀ j : Fin 32, m6.readByte (64 + j.val) = m4.readByte (64 + j.val) := fun j => by
      have h1 := wordCopyMem_readByte m5 fp (fp + 96) 2 (by omega) 2 (Nat.le_refl _) (64 + j.val)
      rw [h1]; simp only [show ¬ (fp + 96 ≤ 64 + j.val ∧ 64 + j.val < fp + 96 + 32 * 2) by omega, ↓reduceIte]
      exact DenoteMemory.Memory.readByte_writeWord_outside _ (fp + 64) _ _ (.inl (by omega))
    have hmw : m6.readWord 64 = m4.readWord 64 := funext hrb
    have humod : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
    rw [hmw]; simp only [m4, readWord_writeWord_self, DenoteMemory.wordValue_valueWord,
      Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, humod, Nat.mod_eq_of_lt hfp256]

private theorem exec_extCallInt2_part1 {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {N fp v0 v1 : Nat} {s : ExtCallInt2M}
    (hfp : (d.world.memory 64).val = fp)
    (hge : 96 ≤ fp) (hlim : fp + 160 ≤ yulMemoryCallRangeLimit) (hN256 : N < 256)
    (hse0 : signExtW N v0 = v0) (hse1 : signExtW N v1 = v1)
    (hm0 : lookupValue d.bindings s.m0 = v0) (hm1 : lookupValue d.bindings s.m1 = v1)
    (hp1q1 : s.p1 ≠ s.q1) (h0p1 : s.m0 ≠ s.p1) (h0q1 : s.m0 ≠ s.q1)
    (h1p1 : s.m1 ≠ s.p1) (h1q1 : s.m1 ≠ s.q1) :
    let m1 := d.world.byteMemory.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + 64)))
    let m3 := (m1.writeWord fp (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v0))).writeWord
      (fp + 32) (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v1))
    let st2 := { d with world := d.world.installPhysicalMemory m3, bindings := bindValue (bindValue (bindValue d.bindings s.p1 fp) s.q1 (fp + 64)) s.srcV fp }
    execStmtList oracle fields d
      (allocBlock s.p1 s.q1 (.literal 64) ++
       [.mstore (.add (.localVar s.p1) (.literal 0)) (.signextend (.literal (N / 8 - 1)) (.localVar s.m0)),
        .mstore (.add (.localVar s.p1) (.literal 32)) (.signextend (.literal (N / 8 - 1)) (.localVar s.m1)),
        .letVar s.srcV (.localVar s.p1)]) = .continue st2 ∧
    PhysicalMemory.Coherent st2.world ∧ (st2.world.memory 64).val = fp + 64 := by
  intro m1 m3 st2
  have hlim64 : fp + 64 < 2 ^ 64 := by unfold yulMemoryCallRangeLimit at hlim; omega
  have hw64 : wordNormalize 64 = 64 := wordNormalize_eq_of_lt (by decide)
  have hw0 : wordNormalize 0 = 0 := wordNormalize_eq_of_lt (by decide); have hw32 : wordNormalize 32 = 32 := wordNormalize_eq_of_lt (by decide)
  have hwB : wordNormalize (N / 8 - 1) = N / 8 - 1 := wordNormalize_eq_of_lt (lt_trans (by omega : N / 8 - 1 < 256) (by decide))
  obtain ⟨hA1, _, _, _⟩ := exec_allocBlock_ge96 (oracle := oracle) (fields := fields) (st := d)
    (sizeExpr := .literal 64) hfp hge hp1q1 (by simp [Denote.evalExpr, hw64]) hlim64
  have hfp0 : (Verity.Core.Uint256.ofNat fp + Verity.Core.Uint256.ofNat 0).val = fp := uint256_add_eq (by omega)
  have hfp32 : (Verity.Core.Uint256.ofNat fp + Verity.Core.Uint256.ofNat 32).val = fp + 32 := uint256_add_eq (by omega)
  have hC2 : PhysicalMemory.Coherent st2.world := coherent_install _ _
  have hF2 : (st2.world.memory 64).val = fp + 64 := by
    rw [hC2 64]
    have hmw : m3.readWord 64 = m1.readWord 64 := funext fun j => by
      simp only [m3, DenoteMemory.Memory.readWord]
      rw [DenoteMemory.Memory.readByte_writeWord_outside _ (fp + 32) _ _ (.inl (by omega)),
        DenoteMemory.Memory.readByte_writeWord_outside _ fp _ _ (.inl (by omega))]
    have humod : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
    simp only [st2, Verity.ContractState.installPhysicalMemory, hmw, m1, readWord_writeWord_self,
      DenoteMemory.wordValue_valueWord, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, humod,
      Nat.mod_eq_of_lt (by omega : fp + 64 < 2 ^ 256)]
  refine ⟨?_, hC2, hF2⟩
  rw [Proofs.ModularCalls.execStmtList_append, hA1]
  simp only [execStmtList, execStmt, Denote.evalExpr, hw0, hw32, hwB, Option.bind_some, bind, pure,
    lookupValue_bindValue_other _ _ hp1q1, lookupValue_bindValue_eq,
    lookupValue_bindValue_other _ _ h0q1, lookupValue_bindValue_other _ _ h0p1,
    lookupValue_bindValue_other _ _ h1q1, lookupValue_bindValue_other _ _ h1p1, hm0, hm1, hfp0, hfp32]
  simp only [show ((Verity.Core.Uint256.ofNat (N / 8 - 1)).signextend (Verity.Core.Uint256.ofNat v0)).val = v0 from hse0,
    show ((Verity.Core.Uint256.ofNat (N / 8 - 1)).signextend (Verity.Core.Uint256.ofNat v1)).val = v1 from hse1,
    Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord,
    Verity.ContractState.installPhysicalMemory, st2, m3, m1]

private theorem exec_extCallInt2_part2 {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {sel fp : Nat} {s : ExtCallInt2M} {m3 : DenoteMemory.Memory}
    (hF2 : ((d.world.installPhysicalMemory m3).memory 64).val = fp + 64)
    (hge : 96 ≤ fp) (hlim : fp + 160 ≤ yulMemoryCallRangeLimit) (hsel : sel < 2 ^ 32)
    (hsp2 : s.srcV ≠ s.p2) (hsq2 : s.srcV ≠ s.q2) (hsi : s.srcV ≠ s.iv)
    (hp2q2 : s.p2 ≠ s.q2) (hp2i : s.p2 ≠ s.iv) (hptl : s.ptrV ≠ s.lenV) :
    let st2 := { d with world := d.world.installPhysicalMemory m3, bindings := bindValue (bindValue (bindValue d.bindings s.p1 fp) s.q1 (fp + 64)) s.srcV fp }
    let m5 := (m3.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + 160)))).writeWord
      (fp + 64) (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat sel))
    ∃ bsL, execStmtList oracle fields st2
      (allocBlock s.p2 s.q2 ExtCallInt2M.sizeExpr96 ++
       [.mstore (.localVar s.p2) (.literal sel),
        .forEach s.iv (.div (.add (.literal 64) (.literal 31)) (.literal 32)) (wordCopyAdd32Body s.iv s.srcV s.p2),
        .letVar s.ptrV (.add (.localVar s.p2) (.literal 28)), .letVar s.lenV (.add (.literal 64) (.literal 4))]) =
      .continue { d with world := d.world.installPhysicalMemory (wordCopyMem m5 fp (fp + 96) 2), bindings := bindValue (bindValue bsL s.ptrV (fp + 92)) s.lenV 68 } ∧
      (∀ u, u ≠ s.iv → lookupValue bsL u = lookupValue (bindValue (bindValue st2.bindings s.p2 (fp + 64)) s.q2 (fp + 160)) u) ∧
      lookupValue (bindValue (bindValue bsL s.ptrV (fp + 92)) s.lenV 68) s.ptrV = fp + 92 ∧
      lookupValue (bindValue (bindValue bsL s.ptrV (fp + 92)) s.lenV 68) s.lenV = 68 := by
  intro st2 m5
  have hlim160 : fp + 64 + 96 < 2 ^ 64 := by unfold yulMemoryCallRangeLimit at hlim; omega
  have hsz96 : Denote.evalExpr oracle fields { st2 with bindings := bindValue st2.bindings s.p2 (fp + 64) } ExtCallInt2M.sizeExpr96 = some 96 := by
    simp only [ExtCallInt2M.sizeExpr96, Denote.evalExpr, Option.bind_some, bind, pure]; decide
  obtain ⟨hA2, _, _, _⟩ := exec_allocBlock_ge96 (oracle := oracle) (fields := fields) (st := st2) hF2 (by omega) hp2q2 hsz96 hlim160
  set m4 := m3.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + 160)))
  set st3 := { st2 with world := st2.world.installPhysicalMemory m4, bindings := bindValue (bindValue st2.bindings s.p2 (fp + 64)) s.q2 (fp + 160) }
  set st4 := { st3 with world := st3.world.installPhysicalMemory m5 }
  obtain ⟨bsL, hLexec, hLkeep, _⟩ := forEach_wordCopy_add32 st4 (oracle := oracle) (fields := fields) (iv := s.iv)
    (srcV := s.srcV) (dstV := s.p2) (cnt := .div (.add (.literal 64) (.literal 31)) (.literal 32))
    (s := fp) (d := fp + 64) (n := 2) (coherent_install _ _) (by simp only [Denote.evalExpr, Option.bind_some, bind, pure]; decide)
    (by simp [st4, st3, st2, lookupValue_bindValue_other _ _ hsq2, lookupValue_bindValue_other _ _ hsp2])
    (by simp [st4, st3, lookupValue_bindValue_other _ _ hp2q2])
    hsi hp2i (by unfold yulMemoryCallRangeLimit at hlim; omega) (.inl (by omega))
  have hsum92 : (Verity.Core.Uint256.ofNat (fp + 64) + Verity.Core.Uint256.ofNat 28).val = fp + 92 := uint256_add_eq (by omega)
  have hsum68 : (Verity.Core.Uint256.ofNat 64 + Verity.Core.Uint256.ofNat 4).val = 68 := by decide
  have hwSel : wordNormalize sel = sel := wordNormalize_eq_of_lt (lt_trans hsel (by decide))
  have hw28 : wordNormalize 28 = 28 := wordNormalize_eq_of_lt (by decide); have hw64 : wordNormalize 64 = 64 := wordNormalize_eq_of_lt (by decide); have hw4 : wordNormalize 4 = 4 := wordNormalize_eq_of_lt (by decide)
  refine ⟨bsL, ?_, hLkeep, by rw [lookupValue_bindValue_other _ _ hptl, lookupValue_bindValue_eq], lookupValue_bindValue_eq _ _ _⟩
  have hA2' : execStmtList oracle fields st2 (allocBlock s.p2 s.q2 ExtCallInt2M.sizeExpr96) = .continue st3 := by
    simpa [st3, m4, st2, Verity.ContractState.installPhysicalMemory, show fp + 64 + 96 = fp + 160 by omega] using hA2
  have hMst : execStmt oracle fields st3 (.mstore (.localVar s.p2) (.literal sel)) = .continue st4 := by
    simp only [execStmt, Denote.evalExpr, hwSel, st3, st4, m5, m4, lookupValue_bindValue_other _ _ hp2q2, lookupValue_bindValue_eq, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory]
  have h4step : execStmt oracle fields st4 (.forEach s.iv (.div (.add (.literal 64) (.literal 31)) (.literal 32)) (wordCopyAdd32Body s.iv s.srcV s.p2)) = .continue { st4 with world := st4.world.installPhysicalMemory (wordCopyMem m5 fp (fp + 96) 2), bindings := bsL } := by
    simpa only [st4, Verity.ContractState.installPhysicalMemory, show fp + 64 + 32 = fp + 96 by omega] using hLexec
  rw [Proofs.ModularCalls.execStmtList_append, hA2']; simp only [execStmtList, hMst, h4step]
  have hp2L : lookupValue bsL s.p2 = fp + 64 := by rw [hLkeep s.p2 hp2i]; simp [st4, st3, lookupValue_bindValue_other _ _ hp2q2]
  simp only [execStmt, Denote.evalExpr, hw28, hw64, hw4, Option.bind_some, bind, pure, hp2L, hsum92, hsum68, st4, st3, st2, Verity.ContractState.installPhysicalMemory]

private theorem exec_extCallInt2_setup {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {N sel fp v0 v1 : Nat} {s : ExtCallInt2M}
    (hfp : (d.world.memory 64).val = fp)
    (hge : 96 ≤ fp) (hlim : fp + 160 ≤ yulMemoryCallRangeLimit) (hN256 : N < 256)
    (hsel : sel < 2 ^ 32) (hv0 : v0 < 2 ^ 256) (hv1 : v1 < 2 ^ 256)
    (hse0 : signExtW N v0 = v0) (hse1 : signExtW N v1 = v1)
    (hm0 : lookupValue d.bindings s.m0 = v0) (hm1 : lookupValue d.bindings s.m1 = v1)
    (hnd : s.wr.Nodup) (hT : s.mTarget ∉ s.wr) (h0n : s.m0 ∉ s.wr) (h1n : s.m1 ∉ s.wr) :
    ∃ bs m6,
      execStmtList oracle fields d (s.prefixStmts N sel) =
        .continue { d with world := d.world.installPhysicalMemory m6, bindings := bs } ∧
      BytesObs m6 (fp + 92) (wordToBytesBE 4 sel ++ w32 v0 ++ w32 v1) ∧
      (DenoteMemory.wordValue (m6.readWord 64)).val = fp + 160 ∧
      lookupValue bs s.ptrV = fp + 92 ∧ lookupValue bs s.lenV = 68 ∧
      lookupValue bs s.mTarget = lookupValue d.bindings s.mTarget ∧
      ∀ u, u ∉ s.wr → lookupValue bs u = lookupValue d.bindings u := by
  simp only [ExtCallInt2M.wr, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hT h0n h1n
  obtain ⟨⟨hp1q1, _⟩, _, ⟨hsp2, hsq2, hsi, _⟩, ⟨hp2q2, hp2i, _⟩, _, _, ⟨hptl, _⟩, _⟩ := hnd
  obtain ⟨hP1, _, hF2⟩ := exec_extCallInt2_part1 (oracle := oracle) (fields := fields) (d := d)
    hfp hge hlim hN256 hse0 hse1 hm0 hm1 hp1q1 h0n.1 h0n.2.1 h1n.1 h1n.2.1
  set m3 := ((d.world.byteMemory.writeWord 64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (fp + 64)))).writeWord
    fp (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v0))).writeWord (fp + 32) (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v1))
  obtain ⟨bsL, hP2, hLkeep, hPtr, hLen⟩ := exec_extCallInt2_part2 (oracle := oracle) (fields := fields) (d := d)
    (sel := sel) (fp := fp) (s := s) (m3 := m3) hF2 hge hlim hsel hsp2 hsq2 hsi hp2q2 hp2i hptl
  have hfp256 : fp + 160 < 2 ^ 256 := Nat.lt_of_le_of_lt hlim (by unfold yulMemoryCallRangeLimit; decide)
  obtain ⟨hObs, hFpEnd⟩ := bytesObs_payload_int2 (m0 := d.world.byteMemory) hge hfp256 hsel hv0 hv1
  have hkeepAll : ∀ u, u ∉ s.wr → lookupValue (bindValue (bindValue bsL s.ptrV (fp + 92)) s.lenV 68) u = lookupValue d.bindings u := fun u hu => by
    simp only [ExtCallInt2M.wr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, _, _⟩ := hu
    rw [lookupValue_bindValue_other _ _ u8, lookupValue_bindValue_other _ _ u7, hLkeep u u6]
    simp [lookupValue_bindValue_other _ _ u5, lookupValue_bindValue_other _ _ u4,
      lookupValue_bindValue_other _ _ u3, lookupValue_bindValue_other _ _ u2, lookupValue_bindValue_other _ _ u1]
  refine ⟨_, _, ?_, hObs, hFpEnd, hPtr, hLen, hkeepAll s.mTarget (by simp [ExtCallInt2M.wr, hT]), hkeepAll⟩
  have hsp : s.prefixStmts N sel =
      (allocBlock s.p1 s.q1 (.literal 64) ++
       [.mstore (.add (.localVar s.p1) (.literal 0)) (.signextend (.literal (N / 8 - 1)) (.localVar s.m0)),
        .mstore (.add (.localVar s.p1) (.literal 32)) (.signextend (.literal (N / 8 - 1)) (.localVar s.m1)),
        .letVar s.srcV (.localVar s.p1)]) ++
      (allocBlock s.p2 s.q2 ExtCallInt2M.sizeExpr96 ++
       [.mstore (.localVar s.p2) (.literal sel),
        .forEach s.iv (.div (.add (.literal 64) (.literal 31)) (.literal 32)) (wordCopyAdd32Body s.iv s.srcV s.p2),
        .letVar s.ptrV (.add (.localVar s.p2) (.literal 28)), .letVar s.lenV (.add (.literal 64) (.literal 4))]) := by
    simp [ExtCallInt2M.prefixStmts, List.append_assoc]
  rw [hsp, Proofs.ModularCalls.execStmtList_append, hP1]; exact hP2

/-! ## SolidCore evaluation & main byte-level soundness (`stmtOKN_extCallVoidInt2`) -/

private theorem map_normByte_wordToBytesBE : ∀ n w, (wordToBytesBE n w).map normByte = wordToBytesBE n w
  | 0, _ => rfl
  | n + 1, w => by
      simp only [wordToBytesBE, List.map_append, List.map_cons, List.map_nil, map_normByte_wordToBytesBE n]
      congr 2; simp [normByte, SolidCore.Solidity.Shared.Account.byte]

private theorem eval_extCallInt2_args {ctx : Context} {rt : Runtime} {cTarget c0 c1 : String}
    {sel tv v0 v1 : Nat} (hsel : sel < 2 ^ 32)
    (hT : rt.lookupLocal? cTarget = some (.word tv))
    (h0 : rt.lookupLocal? c0 = some (.int v0)) (h1 : rt.lookupLocal? c1 = some (.int v1)) :
    let cd := wordToBytesBE 4 sel ++ w32 v0 ++ w32 v1
    (Expr.var cTarget).evalWithRuntimeByContext ctx rt = .ok (.word tv, rt) ∧
    (Expr.word 0).evalWithRuntimeByContext ctx rt = .ok (.word 0, rt) ∧
    (Expr.encode .withSelector (some (.word sel)) [] [.int256, .int256] [.var c0, .var c1]).evalWithRuntimeByContext ctx rt =
      .ok (.bytes cd, rt) ∧ (Value.bytes cd).asBytes? = some cd := by
  intro cd
  have henc : abiEncodeValues? [.int256, .int256] [.int v0, .int v1] = some (w32 v0 ++ w32 v1) := by
    simp only [abiEncodeValues?, abiEncodeValuesAux?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
      Ty.isDynamicAbi, Ty.staticAbiHeadWords?, abiEncodeStaticValue?, abiStaticBytes?, w32,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, Option.bind]
  have hsbT : rt.lookupStorageBase? cTarget = none := by simp [Runtime.lookupStorageBase?, hT]
  have hsb0 : rt.lookupStorageBase? c0 = none := by simp [Runtime.lookupStorageBase?, h0]
  have hsb1 : rt.lookupStorageBase? c1 = none := by simp [Runtime.lookupStorageBase?, h1]
  have hmat : rt.materializeForValueUseList ctx [.int v0, .int v1] = .ok [.int v0, .int v1] := by
    simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, bind, Except.bind]
  have hcdNorm : cd.map normByte = cd := by
    simp only [cd, w32, List.map_append, map_normByte_wordToBytesBE]
  have hselN : SolidCore.Solidity.Shared.norm (normWord sel) = sel := by
    have h1 : normWord sel = sel := VeritySolidCore.Core.norm_of_lt (lt_trans hsel (by decide))
    rw [h1]; exact h1
  refine ⟨by simp [Expr.evalWithRuntimeByContext, Expr.eval, Expr.evalFuel, hsbT, hT,
      Runtime.derefMemoryValue]; rfl,
    by simp [Expr.evalWithRuntimeByContext, Expr.eval, Expr.evalFuel]; rfl, ?_, by simp [Value.asBytes?, hcdNorm]⟩
  simp only [Expr.evalWithRuntimeByContext, Expr.eval, Expr.orderFuel, Expr.listEvalFuel, Expr.evalFuel,
    Expr.evalListFuel, hsb0, hsb1, h0, h1, Runtime.derefMemoryValue, Value.expectWord, Value.expectWordRaw,
    hmat, henc, hselN, SolidCore.Solidity.Source.selectorBytes, liftM, monadLift, MonadLift.monadLift,
    SolI.ofExcept, SolI.foldExpr, solidcore_simps]
  simp only [cd, List.append_assoc]; rfl

private theorem extCallInt2_srel {X : DCtx} {S : DScope} {d0 d d' : DenoteState} {rt rt' : Runtime}
    {wr : List String} (hS0 : SRel X S d0 d rt) (hSto : StorageAgrees d'.world rt'.state)
    (hEnv : EnvFixed d0 d') (hErr : d'.errors = X.errs) (hEvEq : d'.world.events = d.world.events)
    (hL : rt'.locals = rt.locals) (hImm : rt'.state.immutables = rt.state.immutables)
    (hLog : rt'.state.events = rt.state.events) (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false)
    (hsa : S.smallArr = []) (hkeepAll : ∀ u, u ∉ wr → lookupValue d'.bindings u = lookupValue d.bindings u)
    (hfS : ∀ n ∈ S.mnames, n ∉ wr) :
    SRel X S d0 d' rt' :=
  ⟨hSto, fun l hl => by
    have hEq := hkeepAll l.m (hfS l.m (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))
    exact ⟨by simpa [Runtime.lookupLocal?, hL, LocalLink.val, hEq] using (hS0.locals l hl).1,
      by simpa [hEq] using (hS0.locals l hl).2⟩,
   fun p hp => by
    have hpS : p.slotAt d' = p.slotAt d := by
      cases hm' : p.src with
      | none => simp [PtrLink.slotAt, hm']
      | some nm =>
          have hnm := hkeepAll nm (hfS nm (List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, hm'⟩)))
          simp only [PtrLink.slotAt, hm', hnm]
    rw [hpS]; simpa [Runtime.lookupLocal?, hL] using hS0.ptrs p hp,
   fun k hk => by rw [hkeepAll k.1 (hfS k.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))))]; exact hS0.consts k hk,
   fun e he => by simpa [Runtime.lookupLocal?, hL] using hS0.envs e he,
   hEnv, hS0.ctxEnv, hErr, hL ▸ hS0.frames,
   fun r' hr' => by simpa [Runtime.lookupLocal?, hL] using hS0.refs r' hr',
   fun f hfb => by simpa [Runtime.lookupLocal?, hL] using hS0.fb f hfb,
   ⟨hImm ▸ hS0.imm.1, hS0.imm.2⟩,
   by simp only [LogsRel, hEvEq, hLog]; exact hS0.logs,
   fun fp' hfp' => (by rw [hfmpNone] at hfp'; cases hfp'),
   fun h => absurd h (by simp [hcb]),
   fun s' hs' => (by rw [hsa] at hs'; cases hs')⟩

private theorem extCallInt2_ok_world {A : Adv} {cap fp : Nat} {d0 d : DenoteState}
    {bs' : Env} {m6 : DenoteMemory.Memory} {req : ByteExternalCall.Request}
    (hEnv0 : EnvFixed d0 d) (hCode0 : ∀ b, (d.world.accountWorld b).code.length < 2 ^ 256)
    (hfp : fp ≤ cap) (hge : 96 ≤ fp) (hFp6 : (DenoteMemory.wordValue (m6.readWord 64)).val = fp + 160)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hAcc : A.accepts req (d.world.installPhysicalMemory m6) = true)
    (hObsSucc : (A.respond req (d.world.installPhysicalMemory m6)).succeeded = true)
    (hFK : FrameKept (d.world.installPhysicalMemory m6) (ByteExternalCall.execute A req (d.world.installPhysicalMemory m6)).world) :
    let obs := ByteExternalCall.execute A req (d.world.installPhysicalMemory m6)
    let w1 := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 0
    let d' : DenoteState := { d with world := { w1 with rawReturndata := some obs.returndata }, bindings := bs', byteCallAccesses := d.byteCallAccesses ++ obs.touched }
    d'.world.events = d.world.events ∧ EnvFixed d0 d' ∧ PhysicalMemory.Coherent d'.world ∧
    (96 ≤ (d'.world.memory 64).val ∧ (d'.world.memory 64).val ≤ cap + 160) ∧
    (∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256) := by
  intro obs w1 d'
  set w0 := d.world.installPhysicalMemory m6
  have hObsW : obs.world = (A.respond req w0).commit w0 := by simp [obs, ByteExternalCall.execute, w0]
  have hEvEq : d'.world.events = d.world.events := by
    simpa [d', w1, Verity.ContractState.copyPhysicalMemory, hObsW, w0, Verity.ContractState.installPhysicalMemory] using
      hEvA req w0 hObsSucc
  have hTx := hTxA req w0 hAcc hObsSucc
  have hEnv' : EnvFixed d0 d' := by
    obtain ⟨es, et, eo, ec, ev, ets, eb, eba, eg, eimm⟩ := hEnv0
    have hFKw : FrameKept w0 ((A.respond req w0).commit w0) := hObsW ▸ hFK
    exact ⟨by change obs.world.sender.val = _; rw [hObsW, hFKw.env.1]; exact es,
      by change obs.world.thisAddress.val = _; rw [hObsW, hFKw.env.2.1]; exact et,
      by change obs.world.txOrigin.val = _; rw [hObsW, hTx.1]; exact eo,
      by change obs.world.chainId.val = _; rw [hObsW, hTx.2.1]; exact ec,
      by change obs.world.msgValue.val = _; rw [hObsW, hFKw.env.2.2.1]; exact ev,
      by change obs.world.blockTimestamp.val = _; rw [hObsW, hFKw.env.2.2.2]; exact ets,
      by change obs.world.blockNumber.val = _; rw [hObsW, hTx.2.2.1]; exact eb,
      by change obs.world.baseFee.val = _; rw [hObsW, hTx.2.2.2.1]; exact eba,
      by change obs.world.gasPrice.val = _; rw [hObsW, hTx.2.2.2.2]; exact eg, eimm⟩
  have hCoh' : PhysicalMemory.Coherent d'.world := fun offset => by
    simpa [d', w1, Verity.ContractState.copyPhysicalMemory] using
      coherent_install obs.world (obs.world.byteMemory.copyFrom (rawPhysicalByte obs.returndata) 0 0 0) offset
  have hFmp' : 96 ≤ (d'.world.memory 64).val ∧ (d'.world.memory 64).val ≤ cap + 160 := by
    have hbm : obs.world.byteMemory = m6 := hFK.byteMemory
    have hcw : (obs.world.byteMemory.copyFrom (rawPhysicalByte obs.returndata) 0 0 0).readWord 64 = m6.readWord 64 :=
      funext fun j => by simp [DenoteMemory.Memory.readWord, DenoteMemory.Memory.copyFrom, hbm]
    have : (d'.world.memory 64).val = fp + 160 := by
      rw [hCoh' 64]; change (DenoteMemory.wordValue ((obs.world.byteMemory.copyFrom (rawPhysicalByte obs.returndata) 0 0 0).readWord 64)).val = fp + 160
      rw [hcw, hFp6]
    omega
  have hCode' : ∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256 := fun a => by
    simpa [d', w1, Verity.ContractState.copyPhysicalMemory, hObsW, w0, Verity.ContractState.installPhysicalMemory] using
      hCodeA req w0 (by simpa [w0, Verity.ContractState.installPhysicalMemory] using hCode0) a
  exact ⟨hEvEq, hEnv', hCoh', hFmp', hCode'⟩

private theorem extCallInt2_ok_out {X : DCtx} {A : Adv} {gas cap fp tv : Nat}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {s : ExtCallInt2M} {d0 d : DenoteState} {bs : Env} {m6 : DenoteMemory.Memory}
    {rt rtOut : Runtime} {req : ByteExternalCall.Request} {resp : EvmCompiler.Simulation.CallResponse}
    {ei : ExternalInteraction}
    (hR : SRelM X A gas cap noAlias sv S M d0 d rt) (hI : IRel I d rt)
    (hfp : fp ≤ cap) (hge : 96 ≤ fp) (hFp6 : (DenoteMemory.wordValue (m6.readWord 64)).val = fp + 160)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hkeep : ∀ u, u ∉ s.wr → lookupValue bs u = lookupValue d.bindings u)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr)
    (hAcc : A.accepts req (d.world.installPhysicalMemory m6) = true)
    (hObsSucc : (A.respond req (d.world.installPhysicalMemory m6)).succeeded = true)
    (hFK : FrameKept (d.world.installPhysicalMemory m6) (ByteExternalCall.execute A req (d.world.installPhysicalMemory m6)).world)
    (hWR' : WorldRel X.ctx.self (ByteExternalCall.execute A req (d.world.installPhysicalMemory m6)).world resp.postWorld)
    (hRtOut : rtOut.state = ({ rt with state := adoptWorld resp.postWorld X.ctx rt.state }.recordExternalInteraction ei).state ∧
      rtOut.locals = rt.locals ∧ rtOut.memory = rt.memory ∧ rtOut.nextMemory = rt.nextMemory) :
    let obs := ByteExternalCall.execute A req (d.world.installPhysicalMemory m6)
    let w1 := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 0
    let bs' := bindValue (bindValue bs s.rCode ((d.world.installPhysicalMemory m6).accountWorld (Verity.Core.Address.ofNat tv)).code.length) s.rOk 1
    let d' : DenoteState := { d with world := { w1 with rawReturndata := some obs.returndata }, bindings := bs', byteCallAccesses := d.byteCallAccesses ++ obs.touched }
    OutRelN X A gas (cap + 160) true noAlias sv S M I d0 [] true false md rt (.continue d') (.normal rtOut) := by
  intro obs w1 bs' d'; obtain ⟨hStO, hLocO, hMemO, hNxO⟩ := hRtOut
  obtain ⟨hEvEq, hEnv', hCoh', hFmp', hCode'⟩ := extCallInt2_ok_world (bs' := bs') hR.1.base.srel.env hR.1.code256 hfp hge hFp6 hCodeA hEvA hTxA hAcc hObsSucc hFK
  have hkeepAll : ∀ u, u ∉ s.wr → lookupValue d'.bindings u = lookupValue d.bindings u := fun u hu => by
    simp only [d', bs', lookupValue_bindValue_other _ _ (show u ≠ s.rOk from fun e => hu (by simp [ExtCallInt2M.wr, e])),
      lookupValue_bindValue_other _ _ (show u ≠ s.rCode from fun e => hu (by simp [ExtCallInt2M.wr, e]))]; exact hkeep u hu
  have hSto : StorageAgrees d'.world rtOut.state := fun sl hsl => by
    simpa [d', w1, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, hStO, Runtime.recordExternalInteraction, State.loadSlot] using
      storageAgrees_adoptWorld (w := obs.world) (ctx := X.ctx) (cs := rt.state) hWR' sl hsl
  have hWR : WorldRel X.ctx.self d'.world (snapshotWorld X.ctx rtOut.state) := by
    obtain ⟨hSS, hCd⟩ := worldRel_after_adopt_record (w := obs.world) (ctx := X.ctx) (cs := rt.state) (ei := ei) hWR'
    exact ⟨fun sl hsl => by simpa [d', w1, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, hStO, Runtime.recordExternalInteraction] using hSS sl hsl,
      fun a ha => by simpa [d', w1, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, hStO, Runtime.recordExternalInteraction] using hCd a ha⟩
  have hS' := extCallInt2_srel hR.1.base.srel hSto hEnv' hR.1.base.srel.errors hEvEq hLocO
    (by simp [hStO, Runtime.recordExternalInteraction, adoptWorld]) (by simp [hStO, Runtime.recordExternalInteraction, adoptWorld]) hfmpNone hcb hsa hkeepAll hfS
  have hM' : MRel M d' rtOut := hR.2.frame ⟨hNxO ▸ Nat.le_refl _, fun id _ => by simp [Runtime.loadMemory?, hMemO]⟩
    (fun l _ => by simp [Runtime.lookupLocal?, hLocO]) fun l hl f hf => by
      cases hfm : f.m with | none => simp [MemField.val, hfm] | some nm => simp [MemField.val, hfm, hkeepAll nm (hfM nm (List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨f, hf, hfm⟩⟩))]
  have hI' : IRel I d' rtOut := hI.frame (fun l _ => by simp [Runtime.lookupLocal?, hLocO]) fun l hl => by
    cases hlm : l.m with | none => simp [IntLink.val, hlm] | some nm => simp [IntLink.val, hlm, hkeepAll nm (hfI l hl nm hlm)]
  have hThisEq : d'.world.thisAddress.val = d.world.thisAddress.val := hEnv'.this.trans hR.1.base.srel.env.this.symm
  refine ⟨⟨⟨⟨⟨rfl, hS', by simp [hLocO, Shape.refl]⟩, fun _ => ⟨hS', by simpa [hStO, Runtime.recordExternalInteraction] using wf_adoptWorld resp.postWorld X.ctx rt.state, hWR,
    fun hn => by simp [hStO, Runtime.recordExternalInteraction, adoptWorld] at hn, hR.1.base.adv, hR.1.base.gasEq, hCoh', hFmp'⟩⟩,
    fun _ => ⟨fun u hu => by rw [hkeepAll u (hfSv u hu), hThisEq]; exact hR.1.svOK u hu, hLocO ▸ hR.1.naOK, hCode'⟩⟩, hM'⟩, hI'⟩

private def ExtCallInt2Outcome (X : DCtx) (A : Adv) (ans : Answerer) (N sel : Nat)
    (cTarget c0 c1 : String) (s : ExtCallInt2M) (d : DenoteState) (rtE : Runtime) : Prop :=
  (∃ (bs : Env) (m6 : DenoteMemory.Memory) (req : ByteExternalCall.Request) (resp : EvmCompiler.Simulation.CallResponse),
    let obs := ByteExternalCall.execute A req (d.world.installPhysicalMemory m6)
    let w1 := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 0
    let bs' := bindValue (bindValue bs s.rCode ((d.world.installPhysicalMemory m6).accountWorld (Verity.Core.Address.ofNat (lookupValue d.bindings s.mTarget))).code.length) s.rOk 1
    let d' : DenoteState := { d with world := { w1 with rawReturndata := some obs.returndata }, bindings := bs', byteCallAccesses := d.byteCallAccesses ++ obs.touched }
    let cd := wordToBytesBE 4 sel ++ w32 (lookupValue d.bindings s.m0) ++ w32 (lookupValue d.bindings s.m1)
    let rt' := { rtE with state := adoptWorld resp.postWorld X.ctx rtE.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .call (lookupValue d.bindings s.mTarget) cd 0 none))
    StmtEvalsA ans X.table X.ctx rtE (extCallVoidInt2Stmt cTarget c0 c1 sel) (.normal rt') ∧
    execStmtList X.oracle X.fields d (s.stmts N sel) = .continue d' ∧
    (DenoteMemory.wordValue (m6.readWord 64)).val = (d.world.memory 64).val + 160 ∧
    (∀ u, u ∉ s.wr → lookupValue bs u = lookupValue d.bindings u) ∧
    A.accepts req (d.world.installPhysicalMemory m6) = true ∧
    (A.respond req (d.world.installPhysicalMemory m6)).succeeded = true ∧
    FrameKept (d.world.installPhysicalMemory m6) obs.world ∧
    WorldRel X.ctx.self obs.world resp.postWorld) ∨
  (∃ bytes rtR rd,
    StmtEvalsA ans X.table X.ctx rtE (extCallVoidInt2Stmt cTarget c0 c1 sel) (.reverted rtR rd) ∧
    execStmtList X.oracle X.fields d (s.stmts N sel) = .revertWithData bytes ∧
    RevertAgrees X.P bytes rd)

private theorem extCallInt2_step_hasCode {X : DCtx} {A : Adv} {gas N sel : Nat} {ans : Answerer}
    {cTarget c0 c1 : String} {s : ExtCallInt2M} {d : DenoteState} {bs : Env}
    {m6 : DenoteMemory.Memory} {rt rtE : Runtime}
    (E : ExecEnv X A ans) (hWR : WorldRel X.ctx.self d.world (snapshotWorld X.ctx rt.state))
    (hThis : d.world.thisAddress.val = X.ctx.self) (hAdv : d.byteCallAdversary = some A) (hGas : d.byteCallGas = gas)
    (htv : lookupValue d.bindings s.mTarget < 2 ^ 160) (hStE : rtE.state = rt.state)
    (hCodeLen : (rt.state.envAccountCode X.ctx (lookupValue d.bindings s.mTarget)).length =
      (d.world.accountWorld (Verity.Core.Address.ofNat (lookupValue d.bindings s.mTarget))).code.length)
    (hxPre : execStmtList X.oracle X.fields d (s.prefixStmts N sel) = .continue { d with world := d.world.installPhysicalMemory m6, bindings := bs })
    (hObs : BytesObs m6 ((d.world.memory 64).val + 92) (wordToBytesBE 4 sel ++ w32 (lookupValue d.bindings s.m0) ++ w32 (lookupValue d.bindings s.m1)))
    (hFp6 : (DenoteMemory.wordValue (m6.readWord 64)).val = (d.world.memory 64).val + 160)
    (hPtr : lookupValue bs s.ptrV = (d.world.memory 64).val + 92) (hLen : lookupValue bs s.lenV = 68)
    (hTar : lookupValue bs s.mTarget = lookupValue d.bindings s.mTarget)
    (hkeep : ∀ u, u ∉ s.wr → lookupValue bs u = lookupValue d.bindings u)
    (hlim : (d.world.memory 64).val + 160 ≤ yulMemoryCallRangeLimit)
    (hneRC : s.mTarget ≠ s.rCode ∧ s.ptrV ≠ s.rCode ∧ s.lenV ≠ s.rCode)
    (hevT : (Expr.var cTarget).evalWithRuntimeByContext X.ctx rtE = .ok (.word (lookupValue d.bindings s.mTarget), rtE))
    (hevV : (Expr.word 0).evalWithRuntimeByContext X.ctx rtE = .ok (.word 0, rtE))
    (hevC : (Expr.encode .withSelector (some (.word sel)) [] [.int256, .int256] [.var c0, .var c1]).evalWithRuntimeByContext X.ctx rtE =
      .ok (.bytes (wordToBytesBE 4 sel ++ w32 (lookupValue d.bindings s.m0) ++ w32 (lookupValue d.bindings s.m1)), rtE))
    (hHasCode : rtE.state.envAccountHasCode X.ctx (lookupValue d.bindings s.mTarget) = true) :
    ExtCallInt2Outcome X A ans N sel cTarget c0 c1 s d rtE := by
  set fp := (d.world.memory 64).val; set tv := lookupValue d.bindings s.mTarget
  set cd := wordToBytesBE 4 sel ++ w32 (lookupValue d.bindings s.m0) ++ w32 (lookupValue d.bindings s.m1)
  have hNormT : SolidCore.Solidity.Shared.norm tv = tv := by
    have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
    rw [SolidCore.Solidity.Shared.norm, hwm]; exact Nat.mod_eq_of_lt (lt_trans htv (by decide))
  have hPos : 0 < ((d.world.installPhysicalMemory m6).accountWorld (Verity.Core.Address.ofNat tv)).code.length := by
    have hne : rt.state.envAccountCode X.ctx tv ≠ [] := by simpa [State.envAccountHasCode, hStE] using hHasCode
    rw [Verity.ContractState.installPhysicalMemory, ← hCodeLen]; exact List.length_pos_of_ne_nil hne
  let cdBytes := (List.range 68).map fun i => UInt8.ofNat ((d.world.installPhysicalMemory m6).physicalByte (fp + 92 + i)).val
  set req : ByteExternalCall.Request := { kind := .call, caller := (d.world.installPhysicalMemory m6).thisAddress.val, target := tv % 2 ^ 160, value := 0, calldata := cdBytes, gas := gas }
  have hReqIm : ReqImage req (scCallQuery X.ctx rtE .call tv cd) := by
    have hcdLen : cd.length = 68 := by simp [cd, Bytes.wordToBytesBE_len, w32, SolidCore.Solidity.Source.wordBytes]
    have hnw : normWord tv = tv := hNormT
    simpa [req, cdBytes, hcdLen, hnw, scCallQuery, hStE] using reqImage_of_obs (w := d.world.installPhysicalMemory m6)
      (ctx := X.ctx) (rt := rt) (isStatic := false) (gas := gas) hThis.symm htv hObs
  obtain ⟨hAcc, hSucc, hRet, hOk, _⟩ := E.hCorr (d.world.installPhysicalMemory m6) (snapshotWorld X.ctx rtE.state) req
    (buildCallRequest X.ctx .call tv cd 0 none) (by rw [hStE]; exact worldRel_installPhysicalMemory hWR) hReqIm
  have hasB : (Value.bytes cd).asBytes? = some cd := by
    simp [Value.asBytes?, cd, w32, List.map_append, map_normByte_wordToBytesBE]
  cases hSuc : (ans (scCallQuery X.ctx rtE .call tv cd)).success with
  | true =>
      have hObsS : (A.respond req (d.world.installPhysicalMemory m6)).succeeded = true := hSucc.trans hSuc
      obtain ⟨hWR', hFK⟩ := hOk hObsS
      have hMod := exec_amConsumeCall_ok (oracle := X.oracle) (fields := X.fields) (v54 := s.rOk)
        (st := { d with world := d.world.installPhysicalMemory m6, bindings := bs })
        hAdv hGas hTar hPtr hLen hPos (.inr (by omega)) rfl hAcc (by rw [ByteExternalCall.execute]; exact hObsS) hneRC
      exact .inl ⟨bs, m6, req, ans (scCallQuery X.ctx rtE .call tv cd),
        stmtEvalsA_tryExternalCall_void_ok hevT hevV hevC hasB hNormT (.inl E.hns) (.inr hHasCode) rfl hSuc,
        by rw [ExtCallInt2M.stmts, Proofs.ModularCalls.execStmtList_append, hxPre]; dsimp only; rw [ExtCallInt2M.tailStmts]; exact hMod,
        hFp6, hkeep, hAcc, hObsS,
        by simpa [ByteExternalCall.execute] using hFK, by simpa [ByteExternalCall.execute, scCallQuery] using hWR'⟩
  | false =>
      have hObsF : (A.respond req (d.world.installPhysicalMemory m6)).succeeded = false := hSucc.trans hSuc
      have hMod := exec_amConsumeCall_revert (oracle := X.oracle) (fields := X.fields) (v54 := s.rOk)
        (st := { d with world := d.world.installPhysicalMemory m6, bindings := bs })
        hAdv hGas hTar hPtr hLen hPos (.inr (by omega)) rfl hAcc (by rw [ByteExternalCall.execute]; exact hObsF) hneRC
      refine .inr ⟨_, _, _, stmtEvalsA_tryExternalCall_revert hevT hevV hevC hasB hNormT (.inl E.hns) (.inr hHasCode) hSuc,
        by rw [ExtCallInt2M.stmts, Proofs.ModularCalls.execStmtList_append, hxPre]; dsimp only; rw [ExtCallInt2M.tailStmts]; exact hMod, ?_⟩
      have hNormBA : ∀ ba : ByteArray, (byteArrayToBytes ba).map normByte = byteArrayToBytes ba := fun ba => by
        simp only [byteArrayToBytes, List.map_map]
        exact List.map_congr_left fun b _ => by simp [Function.comp, normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt b.toNat_lt]
      simp only [RevertAgrees, VeritySolidCore.Bridge.RevertRel, ByteExternalCall.execute, scCallQuery, hNormBA]
      exact (encodeRevertData_fromRawBytes_ba X.P _).trans (congrArg some hRet.symm)

/-- Shared core execution of `extCallVoidInt2Stmt` against `s.stmts N sel` for both direct calls
    and internal wrapper helpers. -/
private theorem extCallInt2_step {X : DCtx} {A : Adv} {gas cap N sel : Nat} {ans : Answerer}
    {cTarget c0 c1 : String} {s : ExtCallInt2M} {d : DenoteState} {rt rtE : Runtime}
    (E : ExecEnv X A ans) (hN256 : N < 256) (hsel : sel < 2 ^ 32)
    (hnd : s.wr.Nodup) (hTn : s.mTarget ∉ s.wr) (h0n : s.m0 ∉ s.wr) (h1n : s.m1 ∉ s.wr)
    (hcap : cap + 160 ≤ yulMemoryCallRangeLimit)
    (hFmp : 96 ≤ (d.world.memory 64).val ∧ (d.world.memory 64).val ≤ cap)
    (hWR : WorldRel X.ctx.self d.world (snapshotWorld X.ctx rt.state))
    (hThis : d.world.thisAddress.val = X.ctx.self) (hAdv : d.byteCallAdversary = some A) (hGas : d.byteCallGas = gas)
    (htv : lookupValue d.bindings s.mTarget < 2 ^ 160)
    (hCodeLen : (rt.state.envAccountCode X.ctx (lookupValue d.bindings s.mTarget)).length =
      (d.world.accountWorld (Verity.Core.Address.ofNat (lookupValue d.bindings s.mTarget))).code.length)
    (hv0 : lookupValue d.bindings s.m0 < 2 ^ 256) (hv1 : lookupValue d.bindings s.m1 < 2 ^ 256)
    (hse0 : signExtW N (lookupValue d.bindings s.m0) = lookupValue d.bindings s.m0)
    (hse1 : signExtW N (lookupValue d.bindings s.m1) = lookupValue d.bindings s.m1)
    (hStE : rtE.state = rt.state)
    (hluT : rtE.lookupLocal? cTarget = some (.word (lookupValue d.bindings s.mTarget)))
    (hlu0 : rtE.lookupLocal? c0 = some (.int (lookupValue d.bindings s.m0)))
    (hlu1 : rtE.lookupLocal? c1 = some (.int (lookupValue d.bindings s.m1))) :
    ExtCallInt2Outcome X A ans N sel cTarget c0 c1 s d rtE := by
  set tv := lookupValue d.bindings s.mTarget
  obtain ⟨bs, m6, hxPre, hObs, hFp6, hPtr, hLen, hTar, hkeep⟩ :=
    exec_extCallInt2_setup (oracle := X.oracle) (fields := X.fields) (d := d) rfl
      hFmp.1 (by omega) hN256 hsel hv0 hv1 hse0 hse1 rfl rfl hnd hTn h0n h1n
  obtain ⟨hevT, hevV, hevC, hasB⟩ := eval_extCallInt2_args (ctx := X.ctx) hsel hluT hlu0 hlu1
  have hneRC : s.mTarget ≠ s.rCode ∧ s.ptrV ≠ s.rCode ∧ s.lenV ≠ s.rCode :=
    ⟨fun e => hTn (by simp [ExtCallInt2M.wr, e]), fun e => by simp [ExtCallInt2M.wr, e] at hnd,
     fun e => by simp [ExtCallInt2M.wr, e] at hnd⟩
  by_cases hHasCode : rtE.state.envAccountHasCode X.ctx tv = true
  · exact extCallInt2_step_hasCode E hWR hThis hAdv hGas htv hStE hCodeLen hxPre hObs hFp6 hPtr hLen hTar hkeep (by omega) hneRC hevT hevV hevC hHasCode
  · have hNoC : rtE.state.envAccountHasCode X.ctx tv = false := Bool.eq_false_iff.mpr hHasCode
    have hZero : ((d.world.installPhysicalMemory m6).accountWorld (Verity.Core.Address.ofNat tv)).code.length = 0 := by
      have hnil : rt.state.envAccountCode X.ctx tv = [] := by simpa [State.envAccountHasCode, hStE] using hNoC
      rw [Verity.ContractState.installPhysicalMemory, ← hCodeLen, hnil]; rfl
    have hNormT : SolidCore.Solidity.Shared.norm tv = tv := by
      have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
      rw [SolidCore.Solidity.Shared.norm, hwm]; exact Nat.mod_eq_of_lt (lt_trans htv (by decide))
    have hMod := exec_amConsumeCall_emptyCode (oracle := X.oracle) (fields := X.fields) (v53 := s.rCode)
      (st := { d with world := d.world.installPhysicalMemory m6, bindings := bs }) hTar hZero
    have hTail : s.tailStmts =
        [.ecm (Compiler.ECM.SolidityExtCodeSize.module s.rCode) [.localVar s.mTarget],
         .ite (.eq (.localVar s.rCode) (.literal 0)) [.revertEmpty] []] ++
        [.ecm (Compiler.ECM.YulMemoryCall.module false s.rOk) [.localVar s.mTarget, .localVar s.ptrV, .localVar s.lenV, .literal 0, .literal 0],
         .ite (.eq (.localVar s.rOk) (.literal 0)) [.revertReturndata] []] := rfl
    exact .inr ⟨_, _, _, stmtEvalsA_tryExternalCall_noCode hevT hevV hevC hasB hNormT (.inl E.hns) hNoC,
      by rw [ExtCallInt2M.stmts, Proofs.ModularCalls.execStmtList_append, hxPre]; dsimp only; rw [hTail, Proofs.ModularCalls.execStmtList_append, hMod],
      by show ABI.Contract.encodeRevertData? X.P _ = _; rfl⟩

/-- **R3c (void external `.call` with selector + 2 `intN` args, `stmtOKN_extCallVoidInt2`)**. -/
theorem stmtOKN_extCallVoidInt2 {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N sel : Nat} {cTarget c0 c1 : String} {s : ExtCallInt2M}
    {lT : LocalLink} {l0 l1 : IntLink} {ms : List VeritySolidCore.Direct.MStmt}
    (E : ExecEnv X A ans) (hm : matchExtCallInt2M? N sel ms = some s)
    (hcap : cap + 160 ≤ yulMemoryCallRangeLimit)
    (hfmp : S.fmp = none) (hsa : S.smallArr = [])
    (hlT : lT ∈ S.locals) (hlTc : lT.c = cTarget) (hlTm : lT.m = s.mTarget)
    (hlTfb : lT.fb32 = false) (hlTb : lT.bits ≤ 160)
    (hl0 : l0 ∈ I) (hl0c : l0.c = c0) (hl0m : l0.m = some s.m0) (hl0b : l0.bits = N)
    (hl1 : l1 ∈ I) (hl1c : l1.c = c1) (hl1m : l1.m = some s.m1) (hl1b : l1.bits = N)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap (cap + 160) noAlias sv S M I S M I true false md
      ms (extCallVoidInt2Stmt cTarget c0 c1 sel) := by
  obtain ⟨hms, h0, h256, h8, hsel, hnd, hTn, h0n, h1n⟩ := matchExtCallInt2M?_inv hm
  intro d0 d rt ⟨hRM, hI⟩
  obtain ⟨hluT, hbdT⟩ := hRM.1.base.srel.locals lT hlT
  rw [hlTc, hlTm, LocalLink.val, hlTfb] at hluT; rw [hlTm] at hbdT
  have htv : lookupValue d.bindings s.mTarget < 2 ^ 160 := Nat.lt_of_lt_of_le hbdT (Nat.pow_le_pow_right (by decide) hlTb)
  have hAt0 := hI.2 l0 hl0; have hAt1 := hI.2 l1 hl1
  have hv0Eq : l0.val d = lookupValue d.bindings s.m0 := by simp [IntLink.val, hl0m]
  have hv1Eq : l1.val d = lookupValue d.bindings s.m1 := by simp [IntLink.val, hl1m]
  have hse0 : signExtW N (lookupValue d.bindings s.m0) = lookupValue d.bindings s.m0 := by
    simpa [← hv0Eq, ← hl0b] using hAt0.2.2.2.2.2 (hl0b.symm ▸ h256)
  have hse1 : signExtW N (lookupValue d.bindings s.m1) = lookupValue d.bindings s.m1 := by
    simpa [← hv1Eq, ← hl1b] using hAt1.2.2.2.2.2 (hl1b.symm ▸ h256)
  have hThis : d.world.thisAddress.val = X.ctx.self := hRM.1.base.srel.env.this.trans hRM.1.base.srel.ctxEnv.2.1.symm
  rcases extCallInt2_step (N := N) (rt := rt) (rtE := rt) E h256 hsel hnd hTn h0n h1n hcap
      hRM.1.base.fmp hRM.1.base.wr hThis hRM.1.base.adv hRM.1.base.gasEq
      htv (envAccountCode_of_sRelE hRM.1.base htv) (hv0Eq ▸ hAt0.2.2.2.1) (hv1Eq ▸ hAt1.2.2.2.1) hse0 hse1 rfl
      hluT (hl0c ▸ hv0Eq ▸ hAt0.2.2.2.2.1) (hl1c ▸ hv1Eq ▸ hAt1.2.2.2.2.1) with
    ⟨bs, m6, req, resp, hev, hx, hFp6, hkeep, hAcc, hObsSucc, hFK, hWR'⟩ | ⟨bytes, rtR, rd, hev, hx, hRev⟩
  · refine ⟨_, hev, ?_⟩; rw [hms, hx]
    exact extCallInt2_ok_out hRM hI hRM.1.base.fmp.2 hRM.1.base.fmp.1 hFp6 E.hCodeA E.hEvA E.hTxA
      hfmp E.hcb hsa hkeep hfS hfM hfI hfSv hAcc hObsSucc hFK hWR' ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨_, hev, ?_⟩; rw [hms, hx]; exact ⟨⟨⟨⟨hRev, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩, trivial⟩

/-! ## Internal helper wrapper `fn(address, intN, intN)` (`stmtOKN_callVoidInt2`) -/

private theorem isCallVoidInt2Fn_inv {N sel : Nat} {G : InternalFunction}
    (h : isCallVoidInt2Fn N sel G = true) :
    ∃ pT p0 p1, G.params = [pT, p0, p1] ∧ G.returns = [] ∧
      0 < N ∧ N < 256 ∧ N % 8 = 0 ∧ sel < 2 ^ 32 ∧
      pT.isStorageRef = false ∧ p0.isStorageRef = false ∧ p1.isStorageRef = false ∧
      pT.ty = .address ∧ p0.ty = .int256 ∧ p1.ty = .int256 ∧
      [pT.name, p0.name, p1.name].Nodup ∧ G.body = callVoidInt2Body pT.name p0.name p1.name N sel := by
  unfold isCallVoidInt2Fn at h; split at h; swap; cases h
  rename_i pT p0 p1 a0 N1 a0' a1 N2 a1' cT sel' c0 c1 hp hr hgb
  split at h; swap; cases h; rename_i ht1 ht2 ht3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h256, h8, hsel⟩, h1⟩, h2⟩, h3⟩, hnd⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨pT, p0, p1, hp, hr, h0, h256, h8, hsel, h1, h2, h3, ht1, ht2, ht3, hnd, hgb⟩

private theorem eval_callVoidInt2_body {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {pT p0 p1 : String} {N sel tv v0 v1 : Nat} {r : Result}
    (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hv0 : v0 < 2 ^ 256) (hv1 : v1 < 2 ^ 256) (hse0 : signExtW N v0 = v0) (hse1 : signExtW N v1 = v1)
    (hnd : [pT, p0, p1].Nodup) (hfr : rt.locals = [[(pT, .word tv), (p0, .int v0), (p1, .int v1)]])
    (hExt : StmtEvalsA ans table ctx rt.pushScope.pushScope (extCallVoidInt2Stmt pT p0 p1 sel) r) :
    StmtEvalsA ans table ctx rt (callVoidInt2Body pT p0 p1 N sel) ((r.mapRuntime Runtime.popScope).mapRuntime Runtime.popScope) := by
  have hcl0 := intCleanup_id_of_signed (checked := ctx.checked) h0 h256 h8 hv0 hse0
  have hcl1 := intCleanup_id_of_signed (checked := ctx.checked) h0 h256 h8 hv1 hse1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨ht0, ht1⟩, ⟨h01, _⟩⟩ := hnd
  have hp0 : rt.pushScope.lookupLocal? p0 = some (.int v0) := by simp [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr, ht0]
  have hp1 : rt.pushScope.lookupLocal? p1 = some (.int v1) := by simp [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr, ht1, h01]
  have he0 : ExprEvals ctx rt.pushScope (.castOp .intCleanup N (.var p0)) (.int v0) rt.pushScope := by
    intro f hf; rcases f with _ | _ | k <;> (try simp [Expr.orderFuel] at hf)
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hp0, Runtime.derefMemoryValue, hcl0, solidcore_simps]
  have he1 : ExprEvals ctx rt.pushScope (.castOp .intCleanup N (.var p1)) (.int v1) rt.pushScope := by
    intro f hf; rcases f with _ | _ | k <;> (try simp [Expr.orderFuel] at hf)
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hp1, Runtime.derefMemoryValue, hcl1, solidcore_simps]
  have hs0 : StmtEvalsA ans table ctx rt.pushScope (.assign (.var p0) (.castOp .intCleanup N (.var p0))) (.normal rt.pushScope) :=
    stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hp0]) (by simp [Runtime.lookupStorageBase?, hp0]) (by simp [hp0]) rfl he0
      (by simp [Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, hfr, ht0])
  have hs1 : StmtEvalsA ans table ctx rt.pushScope (.assign (.var p1) (.castOp .intCleanup N (.var p1))) (.normal rt.pushScope) :=
    stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hp1]) (by simp [Runtime.lookupStorageBase?, hp1]) (by simp [hp1]) rfl he1
      (by simp [Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, hfr, ht1, h01])
  cases r with
  | normal rt' =>
      exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hs0 (stmtListEvalsA_cons_normal hs1
        (stmtListEvalsA_cons_normal (stmtEvalsA_block (stmtListEvalsA_cons_normal hExt (stmtListEvalsA_nil _ _ _ _))) (stmtListEvalsA_nil _ _ _ _)))))
  | reverted rt' rd =>
      exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hs0 (stmtListEvalsA_cons_normal hs1
        (stmtListEvalsA_cons_abrupt (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hExt (by intro _ h; cases h))) (by intro _ h; cases h)))))
  | returned rt' vs =>
      exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hs0 (stmtListEvalsA_cons_normal hs1
        (stmtListEvalsA_cons_abrupt (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hExt (by intro _ h; cases h))) (by intro _ h; cases h)))))
  | broke rt' =>
      exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hs0 (stmtListEvalsA_cons_normal hs1
        (stmtListEvalsA_cons_abrupt (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hExt (by intro _ h; cases h))) (by intro _ h; cases h)))))
  | continued rt' =>
      exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hs0 (stmtListEvalsA_cons_normal hs1
        (stmtListEvalsA_cons_abrupt (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hExt (by intro _ h; cases h))) (by intro _ h; cases h)))))
  | selfdestructed rt' =>
      exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hs0 (stmtListEvalsA_cons_normal hs1
        (stmtListEvalsA_cons_abrupt (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hExt (by intro _ h; cases h))) (by intro _ h; cases h)))))

private theorem callVoidInt2_args_frame {ctx : Context} {rt : Runtime} {G : InternalFunction}
    {pT p0 p1 : BindingDecl} {cTarget c0 c1 : String} {tv v0 v1 : Nat}
    (hp : G.params = [pT, p0, p1]) (hr : G.returns = [])
    (ht1 : pT.ty = .address) (ht2 : p0.ty = .int256) (ht3 : p1.ty = .int256)
    (hluT : rt.lookupLocal? cTarget = some (.word tv))
    (hlu0 : rt.lookupLocal? c0 = some (.int v0)) (hlu1 : rt.lookupLocal? c1 = some (.int v1)) :
    Expr.evalRefArgList ctx rt [.var cTarget, .var c0, .var c1] = pure ([.word tv, .int v0, .int v1], rt) ∧
    G.initialFrame? [.word tv, .int v0, .int v1] = some [(pT.name, .word tv), (p0.name, .int v0), (p1.name, .int v1)] :=
  ⟨by simp [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, Expr.orderFuel,
      Expr.evalRefArg, Expr.eval, Expr.evalFuel, Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?,
      Runtime.derefMemoryValue, hluT, hlu0, hlu1, solidcore_simps],
   by simp [InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings, BindingDecl.bindArgsRef?,
      BindingDecl.bindArgRef?, BindingDecl.bindArg?, hp, hr, ht1, ht2, ht3, Ty.coerceValue?]⟩

/-- **R3c Wrapper (internal helper `fn(address, intN, intN)` calling `extCallVoidInt2Stmt`, bare `internalCall`)**. -/
theorem stmtOKN_callVoidInt2_raw {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N sel : Nat} {g cTarget c0 c1 : String} {s : ExtCallInt2M} {G : InternalFunction}
    {lT : LocalLink} {l0 l1 : IntLink} {ms : List VeritySolidCore.Direct.MStmt}
    (E : ExecEnv X A ans) (hlk : X.table.lookup? g = some G) (hfn : isCallVoidInt2Fn N sel G = true)
    (hm : matchExtCallInt2M? N sel ms = some s) (hcap : cap + 160 ≤ yulMemoryCallRangeLimit)
    (hfmp : S.fmp = none) (hsa : S.smallArr = [])
    (hlT : lT ∈ S.locals) (hlTc : lT.c = cTarget) (hlTm : lT.m = s.mTarget)
    (hlTfb : lT.fb32 = false) (hlTb : lT.bits ≤ 160)
    (hl0 : l0 ∈ I) (hl0c : l0.c = c0) (hl0m : l0.m = some s.m0) (hl0b : l0.bits = N)
    (hl1 : l1 ∈ I) (hl1c : l1.c = c1) (hl1m : l1.m = some s.m1) (hl1b : l1.bits = N)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap (cap + 160) noAlias sv S M I S M I true false md
      ms (.internalCall [] g [.var cTarget, .var c0, .var c1]) := by
  obtain ⟨hms, _, _, _, _, hndM, hTn, h0n, h1n⟩ := matchExtCallInt2M?_inv hm
  obtain ⟨pT, p0, p1, hp, hr, h0, h256, h8, hsel, h1ns, h2ns, h3ns, ht1, ht2, ht3, hndP, hgb⟩ := isCallVoidInt2Fn_inv hfn
  intro d0 d rt ⟨hRM, hI⟩
  obtain ⟨hluT, hbdT⟩ := hRM.1.base.srel.locals lT hlT
  rw [hlTc, hlTm, LocalLink.val, hlTfb] at hluT; rw [hlTm] at hbdT
  have htv : lookupValue d.bindings s.mTarget < 2 ^ 160 := Nat.lt_of_lt_of_le hbdT (Nat.pow_le_pow_right (by decide) hlTb)
  have hAt0 := hI.2 l0 hl0; have hAt1 := hI.2 l1 hl1
  have hv0Eq : l0.val d = lookupValue d.bindings s.m0 := by simp [IntLink.val, hl0m]
  have hv1Eq : l1.val d = lookupValue d.bindings s.m1 := by simp [IntLink.val, hl1m]
  have hse0 : signExtW N (lookupValue d.bindings s.m0) = lookupValue d.bindings s.m0 := by simpa [← hv0Eq, ← hl0b] using hAt0.2.2.2.2.2 (hl0b.symm ▸ h256)
  have hse1 : signExtW N (lookupValue d.bindings s.m1) = lookupValue d.bindings s.m1 := by simpa [← hv1Eq, ← hl1b] using hAt1.2.2.2.2.2 (hl1b.symm ▸ h256)
  obtain ⟨hargs, hfr⟩ := callVoidInt2_args_frame (ctx := X.ctx) hp hr ht1 ht2 ht3 hluT (hl0c ▸ hv0Eq ▸ hAt0.2.2.2.2.1) (hl1c ▸ hv1Eq ▸ hAt1.2.2.2.2.1)
  set rtC : Runtime := { rt with locals := [[(pT.name, .word (lookupValue d.bindings s.mTarget)), (p0.name, .int (lookupValue d.bindings s.m0)), (p1.name, .int (lookupValue d.bindings s.m1))]] }
  have hndP' := hndP; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndP'; obtain ⟨⟨ht0, ht1'⟩, ⟨h01, _⟩⟩ := hndP'
  have Echk : ExecEnv X.chk A ans := ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩
  have hThis : d.world.thisAddress.val = X.ctx.self := hRM.1.base.srel.env.this.trans hRM.1.base.srel.ctxEnv.2.1.symm
  have hCodeLen : (rt.state.envAccountCode X.chk.ctx (lookupValue d.bindings s.mTarget)).length = (d.world.accountWorld (Verity.Core.Address.ofNat (lookupValue d.bindings s.mTarget))).code.length := by simpa [DCtx.chk, State.envAccountCode, State.envAccount?] using envAccountCode_of_sRelE hRM.1.base htv
  rcases extCallInt2_step (X := X.chk) (N := N) (cTarget := pT.name) (c0 := p0.name) (c1 := p1.name) (rt := rt) (rtE := rtC.pushScope.pushScope) Echk h256 hsel hndM
      hTn h0n h1n hcap hRM.1.base.fmp hRM.1.base.wr hThis hRM.1.base.adv hRM.1.base.gasEq htv hCodeLen (hv0Eq ▸ hAt0.2.2.2.1) (hv1Eq ▸ hAt1.2.2.2.1) hse0 hse1 rfl
      (by simp [rtC, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rtC, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, ht0])
      (by simp [rtC, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, ht1', h01]) with
    ⟨bs, m6, req, resp, hEvE, hx, hFp6, hkeep, hAcc, hObsSucc, hFK, hWR'⟩ | ⟨bytes, rtR, rd, hEvE, hx, hRev⟩
  · have hBody := eval_callVoidInt2_body h0 h256 h8 (hv0Eq ▸ hAt0.2.2.2.1) (hv1Eq ▸ hAt1.2.2.2.1) hse0 hse1 hndP rfl hEvE
    dsimp only [DCtx.chk] at hx
    refine ⟨_, stmtEvalsA_internalCall_void (by rw [hargs]; rfl) hlk hr hfr (hgb ▸ hBody), ?_⟩; rw [hms, hx]
    exact extCallInt2_ok_out hRM hI hRM.1.base.fmp.2 hRM.1.base.fmp.1 hFp6 E.hCodeA E.hEvA E.hTxA hfmp E.hcb hsa hkeep hfS hfM hfI hfSv hAcc hObsSucc hFK hWR' ⟨rfl, rfl, rfl, rfl⟩
  · have hBody := eval_callVoidInt2_body h0 h256 h8 (hv0Eq ▸ hAt0.2.2.2.1) (hv1Eq ▸ hAt1.2.2.2.1) hse0 hse1 hndP rfl hEvE
    dsimp only [DCtx.chk] at hx
    refine ⟨_, stmtEvalsA_internalCall_revert (targets := []) (by rw [hargs]; rfl) hlk hfr (hgb ▸ hBody), ?_⟩
    rw [hms, hx]; exact ⟨⟨⟨⟨hRev, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩, trivial⟩

/-- **R3c Wrapper (wrapped in `captureReturn []`)**. -/
theorem stmtOKN_callVoidInt2 {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N sel : Nat} {g cTarget c0 c1 : String} {s : ExtCallInt2M} {G : InternalFunction}
    {lT : LocalLink} {l0 l1 : IntLink} {ms : List VeritySolidCore.Direct.MStmt}
    (E : ExecEnv X A ans) (hlk : X.table.lookup? g = some G) (hfn : isCallVoidInt2Fn N sel G = true)
    (hm : matchExtCallInt2M? N sel ms = some s) (hcap : cap + 160 ≤ yulMemoryCallRangeLimit)
    (hfmp : S.fmp = none) (hsa : S.smallArr = [])
    (hlT : lT ∈ S.locals) (hlTc : lT.c = cTarget) (hlTm : lT.m = s.mTarget)
    (hlTfb : lT.fb32 = false) (hlTb : lT.bits ≤ 160)
    (hl0 : l0 ∈ I) (hl0c : l0.c = c0) (hl0m : l0.m = some s.m0) (hl0b : l0.bits = N)
    (hl1 : l1 ∈ I) (hl1c : l1.c = c1) (hl1m : l1.m = some s.m1) (hl1b : l1.bits = N)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap (cap + 160) noAlias sv S M I S M I true false md
      ms (callStmt [] g [cTarget, c0, c1]) :=
  stmtOKN_captureVoid (stmtOKN_callVoidInt2_raw E hlk hfn hm hcap hfmp hsa hlT hlTc hlTm hlTfb hlTb
    hl0 hl0c hl0m hl0b hl1 hl1c hl1m hl1b hfS hfM hfI hfSv) rfl

end VscExt
