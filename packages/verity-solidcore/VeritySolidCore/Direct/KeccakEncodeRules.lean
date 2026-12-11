import VeritySolidCore.Direct.FB32Rules
import VeritySolidCore.Direct.CallRules

/-!
# Direct rules: `keccak256(abi.encode(w₀, …, wₖ₋₁))` key-hash helpers and `bytes32` aliases

* `stmtOK_assignAliasFB32` / `stmtOK_declAliasFB32`: copying a `bytes32`-tagged local (`fb32 = true`).
* `exec_allocFmp`: the importer's 5-statement free-memory-pointer (`0x40`) allocation block.
* `mstoreWords_exec`: writing `n` words at `p, p + 32, …, p + 32*(n-1)` above `128`.
* `exprEvals_keccakEncodePlain`: SolidCore `keccak256(abi.encode(v₀, …, vₖ₋₁))` for word types.
* `stmtOK_callKeccakEncode`: a pure `keccak256(abi.encode(…))` helper returning `bytes32`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.PhysicalMemory
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## `bytes32` local aliases -/

/-- `x` holds a `Value.fixedBytes 32` in scope `S`. -/
def DScope.holdsFB32 (S : DScope) (x : String) : Bool :=
  S.locals.any (fun l => l.c == x && l.fb32) || S.fb.any (fun p => p.1 == x && p.2.1 == 32)

theorem SRel.fb32_of_holds {d0 d : DenoteState} {rt : Runtime} {x : String}
    (h : SRel X S d0 d rt) (hx : S.holdsFB32 x = true) :
    ∃ w, rt.lookupLocal? x = some (Value.fixedBytes 32 w) := by
  simp only [DScope.holdsFB32, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with ⟨l, hl, rfl, hfb⟩ | ⟨p, hp, rfl, h32⟩
  · have h1 := (h.locals l hl).1
    simp only [LocalLink.val, hfb, ↓reduceIte] at h1
    exact ⟨_, h1⟩
  · have h1 := h.fb p hp
    rw [h32] at h1
    exact ⟨_, h1⟩

theorem stmtEvals_assign_fb32_var {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x y : String} {w0 w : Word} {L' : LocalEnv} (hw256 : w < 2 ^ 256)
    (hx : rt.lookupLocal? x = some (Value.fixedBytes 32 w0))
    (hy : rt.lookupLocal? y = some (Value.fixedBytes 32 w))
    (hL : LocalEnv.assign? rt.locals x (Value.fixedBytes 32 w) = some L') :
    StmtEvals table ctx rt (.assign (LValue.var x) (Expr.var y)) (.normal { rt with locals := L' }) := by
  have hco : Value.coerceLike? (Value.fixedBytes 32 w0) (Value.fixedBytes 32 w) =
      some (Value.fixedBytes 32 w) := by
    simp [Value.coerceLike?, Ty.coerceValue?, normWord_of_lt hw256]
  have hev := (exprEvals_var_fb (ctx := ctx) hy).eval
  have hmem : ∀ z v, rt.lookupLocal? z = some (Value.fixedBytes 32 v) →
      rt.lookupMemoryRef? z = none ∧ rt.lookupStorageBase? z = none := fun z v hz =>
    ⟨by simp [Runtime.lookupMemoryRef?, hz], by simp [Runtime.lookupStorageBase?, hz]⟩
  have hres := resolve_var (ctx := ctx) (hmem x w0 hx).2 hx
  have hw : (ResolvedLValue.local x).write ctx rt (Value.fixedBytes 32 w) =
      .ok { rt with locals := L' } := by
    have hx' : rt.locals.lookup? x = some (Value.fixedBytes 32 w0) := hx
    simp [ResolvedLValue.write, Runtime.assignLocalRefAware?, Runtime.assignLocal?,
      Runtime.lookupLocal?, hx', hco, hL]
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  simp [(hmem x w0 hx).1, (hmem y w hy).1, LValue.wantsMemoryRefRhs, (hmem y w hy).2,
    hev, hres, hw, solidcore_simps]

/-- **`x = y;`** copying a `bytes32`-tagged local into a `bytes32` local. -/
theorem stmtOK_assignAliasFB32 {md : Mode} {x : String} {l : LocalLink} (hl : l ∈ S.locals)
    (hfb : l.fb32 = true) (hbits : l.bits ≤ 256) (hxf : S.holdsFB32 x = true) :
    StmtOK X S ((S.dropC x).addLocal ⟨l.m, x, l.bits, true⟩) true false md []
      (.assign (LValue.var x) (Expr.var l.c)) := by
  intro d0 d rt hR
  obtain ⟨w0, hw0⟩ := hR.fb32_of_holds hxf
  obtain ⟨hy, hb⟩ := hR.locals l hl
  have hw256 : lookupValue d.bindings l.m < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hbits)
  simp only [LocalLink.val, hfb, ↓reduceIte] at hy
  obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.fixedBytes 32 (lookupValue d.bindings l.m)) hw0
  refine ⟨_, stmtEvals_assign_fb32_var hw256 hw0 hy hL, ?_⟩
  rw [execStmtList_nil, declsOf_assign]
  exact ⟨rfl, (hR.assignC hL hlk).addLocal
    (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx') hb, Shape.assign hL⟩

/-- **`bytes32 x;`** (default-initialised to `Value.fixedBytes 32 0`). -/
theorem stmtOK_varDeclNoneFB32 {md : Mode} {x : String} :
    StmtOK X S ((S.dropC x).addFB (x, 32, 0)) true false md []
      (.varDecl (Ty.fixedBytes 32) x none) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_varDecl_none _ _ _ _ _, ?_⟩
  rw [execStmtList_nil, declsOf_varDecl]
  exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addFB
    (by simpa [Ty.defaultValue] using lookup_declareLocal rt x _), shape_declareLocal _ hR.frames⟩

/-- **`bytes32 x = y;`** copying a `bytes32`-tagged local into a fresh `bytes32` declaration. -/
theorem stmtOK_declAliasFB32 {md : Mode} {x : String} {l : LocalLink} (hl : l ∈ S.locals)
    (hfb : l.fb32 = true) (hbits : l.bits ≤ 256) :
    StmtOK X S ((S.dropC x).addLocal ⟨l.m, x, l.bits, true⟩) true false md []
      (.varDecl (Ty.fixedBytes 32) x (some (Expr.var l.c))) := by
  intro d0 d rt hR
  obtain ⟨hy, hb⟩ := hR.locals l hl
  have hw256 : lookupValue d.bindings l.m < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hbits)
  simp only [LocalLink.val, hfb, ↓reduceIte] at hy
  have hco : (Ty.fixedBytes 32).coerceValue? (Value.fixedBytes 32 (lookupValue d.bindings l.m)) =
      some (Value.fixedBytes 32 (lookupValue d.bindings l.m)) := by
    simp [Ty.coerceValue?, normWord_of_lt hw256]
  refine ⟨_, stmtEvals_varDecl_some (exprEvals_var_fb hy) hco, ?_⟩
  rw [execStmtList_nil, declsOf_varDecl]
  exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addLocal
    (by simpa [LocalLink.val] using lookup_declareLocal rt x _) hb, shape_declareLocal _ hR.frames⟩

/-! ## Free-memory-pointer allocation and word-array memory writes -/

/-- The importer's 5-statement FMP allocation block. -/
def allocFmpStmts (pv qv : String) (sz : Nat) : List MStmt :=
  [.letVar pv (.mload (.literal 64)),
   .letVar qv (.add (.localVar pv) (.literal sz)),
   .ite (.le (.localVar qv) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
   .ite (.ge (.localVar qv) (.localVar pv)) [] [.panicCode (.literal 65)],
   .mstore (.literal 64) (.localVar qv)]

theorem exec_allocFmp {d : DenoteState} {pv qv : String} {fp sz : Nat}
    (hm64 : (d.world.memory 64).val = fp)
    (hhi : fp + sz ≤ 18446744073709551615) (hne : pv ≠ qv) :
    let d1 : DenoteState := { d with
      world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (fp + sz)),
      bindings := bindValue (bindValue d.bindings pv fp) qv (fp + sz) }
    execStmtList X.oracle X.fields d (allocFmpStmts pv qv sz) = .continue d1 := by
  have w64 : wordNormalize 64 = 64 := wordNormalize_eq_of_lt (by decide)
  have wsz : wordNormalize sz = sz := wordNormalize_eq_of_lt (by omega)
  have hq256 : fp + sz < 2 ^ 256 := by omega
  have hlim : wordNormalize 18446744073709551615 = 18446744073709551615 :=
    wordNormalize_eq_of_lt (by decide)
  let dA : DenoteState := { d with bindings := bindValue d.bindings pv fp }
  let dB : DenoteState := { dA with bindings := bindValue dA.bindings qv (fp + sz) }
  have e1 : execStmt X.oracle X.fields d (.letVar pv (.mload (.literal 64))) = .continue dA := by
    have hml : Denote.evalExpr X.oracle X.fields d (.mload (.literal 64)) = some fp := by
      unfold Denote.evalExpr
      have h64 : Denote.evalExpr X.oracle X.fields d (.literal 64) = some 64 := by
        rw [eval_literal 64, w64]
      rw [h64]; simp [hm64]
    rw [exec_letVar hml]
  have e2 : execStmt X.oracle X.fields dA (.letVar qv (.add (.localVar pv) (.literal sz))) =
      .continue dB := by
    rw [exec_letVar (by
      rw [eval_add (eval_localVar pv) (eval_literal sz), lookupValue_bindValue_same, wsz,
        uint256_add_val_mod, Nat.mod_eq_of_lt hq256])]
  have e3 : execStmt X.oracle X.fields dB
      (.ite (.le (.localVar qv) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)]) =
      .continue dB := by
    have hc : Denote.evalExpr X.oracle X.fields dB
        (.le (.localVar qv) (.literal 18446744073709551615)) = some 1 := by
      rw [eval_le (eval_localVar qv) (eval_literal _), lookupValue_bindValue_same, hlim]
      simp [Denote.boolWord, hhi]
    rw [exec_ite hc]; simp [execStmtList_nil]
  have e4 : execStmt X.oracle X.fields dB
      (.ite (.ge (.localVar qv) (.localVar pv)) [] [.panicCode (.literal 65)]) = .continue dB := by
    have hc : Denote.evalExpr X.oracle X.fields dB
        (.ge (.localVar qv) (.localVar pv)) = some 1 := by
      rw [eval_ge (eval_localVar qv) (eval_localVar pv), lookupValue_bindValue_same,
        lookupValue_bindValue_other _ _ hne, lookupValue_bindValue_same]
      simp [Denote.boolWord, show fp + sz ≥ fp by omega]
    rw [exec_ite hc]; simp [execStmtList_nil]
  have e5 : execStmt X.oracle X.fields dB (.mstore (.literal 64) (.localVar qv)) =
      .continue { dB with
        world := dB.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (fp + sz)) } := by
    rw [exec_mstore (eval_literal 64) (eval_localVar qv), w64, lookupValue_bindValue_same]
  rw [allocFmpStmts, execStmtList_cons, e1]; simp only; rw [execStmtList_cons, e2]
  simp only; rw [execStmtList_cons, e3]; simp only; rw [execStmtList_cons, e4]
  simp only; rw [execStmtList_singleton, e5]

/-- Write a list of words at `base + 32 * off, base + 32 * (off + 1), …`. -/
def mstoreWordStmts (pv : String) : Nat → List MExpr → List MStmt
  | _, [] => []
  | i, e :: es => .mstore (.add (.localVar pv) (.literal (32 * i))) e :: mstoreWordStmts pv (i + 1) es

private theorem mstoreWord_step {pv : String} {fp fp' k w : Nat} {e : MExpr} {d : DenoteState}
    (hpv : lookupValue d.bindings pv = fp) (hm64 : (d.world.memory 64).val = fp')
    (hcoh : Coherent d.world) (hlo : 128 ≤ fp) (haddr : fp + 32 * k < 2 ^ 256)
    (he : Denote.evalExpr X.oracle X.fields d e = some w) :
    let w1 := d.world.writePhysicalMemoryValue (fp + 32 * k) (Verity.Core.Uint256.ofNat w)
    execStmt X.oracle X.fields d (.mstore (.add (.localVar pv) (.literal (32 * k))) e) =
        .continue { d with world := w1 } ∧
      (w1.memory 64).val = fp' ∧ Coherent w1 := by
  have hadd : Denote.evalExpr X.oracle X.fields d (.add (.localVar pv) (.literal (32 * k))) =
      some (fp + 32 * k) := by
    rw [eval_add (eval_localVar pv) (eval_literal _), hpv, wordNormalize_eq_of_lt (by omega),
      uint256_add_val_mod, Nat.mod_eq_of_lt haddr]
  refine ⟨by rw [exec_mstore hadd he], ?_, writePhysicalMemoryWord_coherent _ _ _⟩
  have h := writePhysicalMemoryWord_outside d.world (fp + 32 * k)
    (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat w)) 64 hcoh (by omega)
  simp only [Verity.ContractState.writePhysicalMemoryValue, h, hm64]

theorem mstoreWords_exec {pv : String} {fp fp' : Nat} :
    ∀ {k : Nat} {es : List MExpr} {ws : List Nat} {d : DenoteState},
      lookupValue d.bindings pv = fp →
      (d.world.memory 64).val = fp' → Coherent d.world →
      128 ≤ fp → fp + 32 * (k + es.length) < 2 ^ 256 →
      List.Forall₂ (fun e w => Denote.evalExpr X.oracle X.fields d e = some w ∧ w < 2 ^ 256 ∧
        exprOnlyEnvAndUnwrittenLocals [] e = true) es ws →
      ∃ w', execStmtList X.oracle X.fields d (mstoreWordStmts pv k es) =
          .continue { d with world := w' } ∧
        (w'.memory 64).val = fp' ∧ Coherent w' ∧
        w'.storageWords = d.world.storageWords ∧ w'.events = d.world.events ∧
        EnvFixed d { d with world := w' } ∧
        (∀ j, j < k → w'.memory (fp + 32 * j) = d.world.memory (fp + 32 * j)) ∧
        (∀ i (hi : i < ws.length), (w'.memory (fp + 32 * (k + i))).val = ws[i])
  | _, [], [], d, _, hm64, hcoh, _, _, .nil =>
      ⟨d.world, execStmtList_nil _ _ _, hm64, hcoh, rfl, rfl, EnvFixed.refl d,
        fun _ _ => rfl, fun _ hi => by cases hi⟩
  | k, e :: es, w :: ws, d, hpv, hm64, hcoh, hlo, hhi, .cons ⟨he, hw, _⟩ hrest => by
      have haddr : fp + 32 * k < 2 ^ 256 := by simp at hhi; omega
      obtain ⟨he1, hm64', hcoh'⟩ := mstoreWord_step (X := X) hpv hm64 hcoh hlo haddr he
      let w1 := d.world.writePhysicalMemoryValue (fp + 32 * k) (Verity.Core.Uint256.ofNat w)
      let d1 : DenoteState := { d with world := w1 }
      have hrest' : List.Forall₂ (fun e w => Denote.evalExpr X.oracle X.fields d1 e = some w ∧
          w < 2 ^ 256 ∧ exprOnlyEnvAndUnwrittenLocals [] e = true) es ws :=
        hrest.imp fun _ _ ⟨he', hw', hs'⟩ =>
          ⟨(eval_after_mstore (X := X) (d := d) (fp + 32 * k) w hs').trans he', hw', hs'⟩
      obtain ⟨w', hx', hm64'', hcoh'', hst', hev', hE', hprev, hnew⟩ :=
        mstoreWords_exec (k := k + 1) (d := d1) hpv hm64' hcoh' hlo (by simp at hhi ⊢; omega) hrest'
      refine ⟨w', by rw [mstoreWordStmts, execStmtList_cons, he1]; exact hx',
        hm64'', hcoh'', hst', hev',
        ⟨hE'.sender, hE'.this, hE'.origin, hE'.chain, hE'.value,
          hE'.ts, hE'.bn, hE'.base, hE'.gas, hE'.imm⟩,
        fun j hj => by
          rw [hprev j (by omega)]
          exact writePhysicalMemoryWord_outside d.world (fp + 32 * k) _ (fp + 32 * j) hcoh (by omega),
        fun i hi => by
          cases i with
          | zero =>
              have h0 := hprev k (by omega)
              simp only [Nat.add_zero] at h0 ⊢
              rw [h0]
              change (w1.memory (fp + 32 * k)).val = w
              rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt hw
          | succ i =>
              simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnew i (by simp at hi; omega)⟩

/-! ## SolidCore `keccak256(abi.encode(…))` for word types -/

/-- A word type acceptable to `abi.encode`: `uint256`, `address` (`< 2^160`), `bool` (`< 2`). -/
def abiWordFits (ty : Ty) (w : Nat) : Prop :=
  (ty = .uint256 ∧ w < 2 ^ 256) ∨ (ty = .address ∧ w < 2 ^ 160) ∨ (ty = .bool ∧ w < 2)

theorem abiWordFits_lt256 {ty : Ty} {w : Nat} (h : abiWordFits ty w) : w < 2 ^ 256 := by
  have h160 : 2 ^ 160 < 2 ^ 256 := by decide
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem abiEncodeStatic_word {ty : Ty} {w : Nat} (h : abiWordFits ty w) :
    abiEncodeStaticValue? ty (Value.word w) = some (wordToBytesBE 32 w) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · simp [abiEncodeStaticValue?, abiStaticBytes?, SolidCore.Solidity.Source.wordBytes]
  · have hlt : SolidCore.Solidity.Shared.norm w <
        1461501637330902918203684832716283019655932542976 := by
      rw [norm_of_lt (abiWordFits_lt256 (Or.inr (Or.inl ⟨rfl, hw⟩)))]; omega
    simp [abiEncodeStaticValue?, abiStaticBytes?, abiAddressFits, hlt,
      SolidCore.Solidity.Source.wordBytes]
  · have h2 : w = 0 ∨ w = 1 := by omega
    rcases h2 with rfl | rfl <;>
      simp [abiEncodeStaticValue?, abiStaticBytes?, wordEq, SolidCore.Solidity.Shared.norm,
        wordModulus_eq, SolidCore.Solidity.Source.wordBytes]

theorem abiEncodeValuesAux_keccakWords : ∀ {tys : List Ty} {ws : List Nat} (o : Nat),
    List.Forall₂ abiWordFits tys ws →
    abiEncodeValuesAux? tys (ws.map Value.word) o =
      some (ws.flatMap (wordToBytesBE 32), [], o)
  | [], [], _, .nil => by simp [abiEncodeValuesAux?]
  | ty :: tys, w :: ws, o, .cons h hr => by
      have hdyn : ty.isDynamicAbi = false := by
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      simp [abiEncodeValuesAux?, hdyn, abiEncodeStatic_word h, abiEncodeValuesAux_keccakWords o hr]

theorem listAbiHeadWords_keccakWords : ∀ {tys : List Ty} {ws : List Nat},
    List.Forall₂ abiWordFits tys ws →
    Ty.listAbiHeadWords? tys = some tys.length
  | [], [], .nil => rfl
  | ty :: tys, _ :: _, .cons h hr => by
      have h1 : ty.abiHeadWords? = some 1 := by
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      simp [Ty.listAbiHeadWords?, h1, listAbiHeadWords_keccakWords hr, Nat.add_comm]

theorem abiEncodeValues_keccakWords {tys : List Ty} {ws : List Nat}
    (h : List.Forall₂ abiWordFits tys ws) :
    abiEncodeValues? tys (ws.map Value.word) = some (ws.flatMap (wordToBytesBE 32)) := by
  simp [abiEncodeValues?, listAbiHeadWords_keccakWords h, abiEncodeValuesAux_keccakWords _ h]

theorem exprListEvals_vars {ctx : Context} {rt : Runtime} :
    ∀ {xs : List String} {ws : List Nat},
      List.Forall₂ (fun x w => rt.lookupLocal? x = some (Value.word w)) xs ws →
      ∀ f, Expr.listEvalFuel (xs.map Expr.var) < f →
        Expr.evalListFuel f ctx rt (xs.map Expr.var) = pure (ws.map Value.word, rt)
  | [], [], .nil, f, hf => by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
      simp [Expr.evalListFuel, solidcore_simps]
  | x :: xs, w :: ws, .cons hx hrest, f, hf => by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
      have h1 := exprEvals_var_word (ctx := ctx) hx g
        (by simp [Expr.listEvalFuel, Expr.orderFuel] at hf ⊢; omega)
      have h2 := exprListEvals_vars (ctx := ctx) hrest g
        (by simp [Expr.listEvalFuel, Expr.orderFuel] at hf ⊢; omega)
      simp [Expr.evalListFuel, h1, h2, solidcore_simps]

private theorem map_normByte_wordToBytesBE (n w : Nat) :
    (wordToBytesBE n w).map normByte = wordToBytesBE n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      simp only [wordToBytesBE, List.map_append, List.map_cons, List.map_nil, ih, normByte]
      congr 2; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))

private theorem map_normByte_flatMap (ws : List Nat) :
    (ws.flatMap (wordToBytesBE 32)).map normByte = ws.flatMap (wordToBytesBE 32) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, List.map_append, map_normByte_wordToBytesBE, ih]

theorem exprEvals_keccakEncodePlain {ctx : Context} {rt : Runtime} {tys : List Ty}
    {xs : List String} {ws : List Nat} (hfit : List.Forall₂ abiWordFits tys ws)
    (hlk : List.Forall₂ (fun x w => rt.lookupLocal? x = some (Value.word w)) xs ws) :
    ExprEvals ctx rt
      (Expr.keccak256 (Expr.encode .plain none [] tys (xs.map Expr.var)))
      (Value.fixedBytes 32 (keccakWord (ws.flatMap (wordToBytesBE 32)))) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hh : Expr.listEvalFuel (xs.map Expr.var) < h := by simp [Expr.orderFuel] at hf; omega
  have hmat := materializeForValueUseList_words ctx rt ws
  rw [Expr.evalFuel, Expr.evalFuel]
  simp [exprListEvals_vars hlk h hh, hmat, abiEncodeValues_keccakWords hfit,
    Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
    Value.asBytes?, SolidCore.Solidity.Source.wordBytes, map_normByte_flatMap, solidcore_simps]

/-! ## Callee body for `keccak256(abi.encode(…))` helpers -/

/-- A preamble statement in a `keccak256(abi.encode(…))` helper: `skip` or `uintCleanup 256` self-assign. -/
def isKeccakHelperPre (ps : List BindingDecl) : CStmt → Bool
  | .skip => true
  | .assign (.var x) (.castOp .uintCleanup 256 (.var y)) =>
      x == y && ps.any (fun p => p.name == x && !p.isStorageRef)
  | _ => false

private theorem lookup_of_forall2_mem {rt : Runtime} {ps : List BindingDecl} {ws : List Nat}
    {p : BindingDecl} {x : String} (hp : p ∈ ps) (hpx : p.name = x)
    (hws : List.Forall₂ (fun p w => rt.lookupLocal? p.name = some (Value.word w) ∧ w < 2 ^ 256) ps ws) :
    ∃ w, rt.lookupLocal? x = some (Value.word w) ∧ w < 2 ^ 256 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hlen := hws.length_eq
  have hiw : i < ws.length := by omega
  have h := (List.forall₂_iff_get.mp hws).2 i hi hiw
  exact ⟨ws[i], hpx ▸ h.1, h.2⟩

theorem stmtListEvals_keccakHelperPre {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ps : List BindingDecl} {ws : List Nat}
    (hws : List.Forall₂ (fun p w => rt.lookupLocal? p.name = some (Value.word w) ∧ w < 2 ^ 256) ps ws) :
    ∀ {ss : List CStmt}, ss.all (isKeccakHelperPre ps) = true →
      StmtListEvals table ctx rt ss (.normal rt)
  | [], _ => ⟨1, by simp [Stmt.evalList, solidcore_simps]⟩
  | s :: ss, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have ih := stmtListEvals_keccakHelperPre (table := table) (ctx := ctx) hws h.2
      cases s with
      | skip => exact stmtListEvals_cons_normal (stmtEvals_skip _ _ _) ih
      | assign lv ce =>
          cases lv with
          | var x =>
              cases ce with
              | castOp k n ce' =>
                  cases k <;> try simp [isKeccakHelperPre] at h
                  cases ce' <;> try simp [isKeccakHelperPre] at h
                  rename_i y
                  have hn : n = 256 := by
                    by_cases h256 : n = 256
                    · exact h256
                    · simp [isKeccakHelperPre, h256] at h
                  subst hn
                  simp only [isKeccakHelperPre, Bool.and_eq_true, beq_iff_eq,
                    List.any_eq_true] at h
                  obtain ⟨⟨rfl, p, hp, hpx, _⟩, _⟩ := h
                  obtain ⟨w, hlk, hlt⟩ := lookup_of_forall2_mem hp hpx hws
                  exact stmtListEvals_cons_normal
                    (stmtEvals_selfCleanupN (by omega) (by omega) hlt hlk) ih
              | _ => simp [isKeccakHelperPre] at h
          | _ => simp [isKeccakHelperPre] at h
      | _ => simp [isKeccakHelperPre] at h

theorem derefDeep_fb32 (r : Runtime) (w : Word) :
    r.derefMemoryValueDeep (Value.fixedBytes 32 w) = .ok (Value.fixedBytes 32 w) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

/-- Finishing a `bytes32`-returning call into a `bytes32` local `t`. -/
theorem finish_returned_fb32 {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    (hb : b.ty = Ty.fixedBytes 32) {r' : Runtime} {w w0 : Word} {L L' : LocalEnv} {t : String}
    (hw : w < 2 ^ 256)
    (ht : LocalEnv.lookup? L t = some (Value.fixedBytes 32 w0))
    (hL : LocalEnv.assign? L t (Value.fixedBytes 32 w) = some L') :
    internalCallFinish G [t] L (.returned r' [Value.fixedBytes 32 w]) =
      pure (.normal { r' with locals := L' }) := by
  have hco : Value.coerceLike? (Value.fixedBytes 32 w0) (Value.fixedBytes 32 w) =
      some (Value.fixedBytes 32 w) := by
    simp [Value.coerceLike?, Ty.coerceValue?, normWord_of_lt hw]
  simp [internalCallFinish, hG, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefDeep_fb32, hb, Ty.coerceValue?, normWord_of_lt hw, internalCallAssign,
    Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?,
    Runtime.lookupLocal?, ht, hco, hL, solidcore_simps]

/-- The full model slice for `keccak256(abi.encode(e₀, …, eₖ₋₁))`. -/
def keccakEncodeModel (pv qv hv : String) (es : List MExpr) : List MStmt :=
  allocFmpStmts pv qv (32 * es.length) ++ mstoreWordStmts pv 0 es ++
    [.letVar hv (.keccak256 (.localVar pv) (.literal (32 * es.length)))]

private theorem eval_after_allocFmp {d : DenoteState} {pv qv : String} {fp sz : Nat}
    {es : List MExpr} {ws : List Nat}
    (hEs : List.Forall₂ (fun e w => Denote.evalExpr X.oracle X.fields d e = some w ∧ w < 2 ^ 256 ∧
      exprOnlyEnvAndUnwrittenLocals [pv, qv] e = true ∧
      exprOnlyEnvAndUnwrittenLocals [] e = true) es ws) :
    let d1 : DenoteState :=
      { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (fp + sz)),
               bindings := bindValue (bindValue d.bindings pv fp) qv (fp + sz) }
    List.Forall₂ (fun e w => Denote.evalExpr X.oracle X.fields d1 e = some w ∧ w < 2 ^ 256 ∧
      exprOnlyEnvAndUnwrittenLocals [] e = true) es ws := by
  intro d1
  have hEF1 : EnvFixed d d1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  exact hEs.imp fun _ _ ⟨he, hw, hns, hns0⟩ =>
    ⟨(eval_stable_of_bindings (X := X) (EnvFixed.refl d) hEF1 hns fun x hx => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hx
      simp [d1, lookupValue_bindValue_other _ _ hx.2, lookupValue_bindValue_other _ _ hx.1]).trans he,
      hw, hns0⟩

/-- Executing the model slice for `keccak256(abi.encode(e₀, …, eₖ₋₁))`. -/
theorem exec_keccakEncodeModel {d : DenoteState} {pv qv hv : String} {es : List MExpr}
    {ws : List Nat} {fp : Nat} (hm64 : (d.world.memory 64).val = fp)
    (hlo : 128 ≤ fp) (hhi : fp + 32 * es.length ≤ 18446744073709551615) (hpq : pv ≠ qv)
    (hEs : List.Forall₂ (fun e w => Denote.evalExpr X.oracle X.fields d e = some w ∧ w < 2 ^ 256 ∧
      exprOnlyEnvAndUnwrittenLocals [pv, qv] e = true ∧
      exprOnlyEnvAndUnwrittenLocals [] e = true) es ws)
    (hK : WordEncodeKeccakAgrees X.oracle) :
    ∃ w', execStmtList X.oracle X.fields d (keccakEncodeModel pv qv hv es) =
        .continue ({ d with
          world := w',
          bindings := bindValue (bindValue (bindValue d.bindings pv fp) qv (fp + 32 * es.length))
            hv (keccakWord (ws.flatMap (wordToBytesBE 32))) } : DenoteState) ∧
      (w'.memory 64).val = fp + 32 * es.length ∧ Coherent w' ∧
      w'.storageWords = d.world.storageWords ∧ w'.events = d.world.events ∧
      EnvFixed d { d with world := w' } := by
  have halloc := exec_allocFmp (X := X) (pv := pv) (qv := qv) (sz := 32 * es.length) hm64 hhi hpq
  let w0 := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (fp + 32 * es.length))
  let d1 : DenoteState :=
    { d with world := w0, bindings := bindValue (bindValue d.bindings pv fp) qv (fp + 32 * es.length) }
  have hpv1 : lookupValue d1.bindings pv = fp := by
    simp [d1, lookupValue_bindValue_other _ _ hpq]
  have hm64_1 : (d1.world.memory 64).val = fp + 32 * es.length := by
    have hq256 : fp + 32 * es.length < 2 ^ 256 := by omega
    change ((d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (fp + 32 * es.length))).memory 64).val = _
    rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt hq256
  obtain ⟨w', hmw, hm64', hcoh', hst', hev', hE', _, hmem⟩ :=
    mstoreWords_exec (X := X) (k := 0) (d := d1) hpv1 hm64_1
      (writePhysicalMemoryWord_coherent _ _ _) hlo (by omega)
      (eval_after_allocFmp (X := X) (fp := fp) (sz := 32 * es.length) hEs)
  have hlen : ws.length = es.length := hEs.length_eq.symm
  have hlt256 : ∀ w ∈ ws, w < 2 ^ 256 := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ((List.forall₂_iff_get.mp hEs).2 i (by omega) hi).2.1
  have hkek : X.oracle.keccakMemorySlice w'.memory fp (32 * ws.length) =
      keccakWord (ws.flatMap (wordToBytesBE 32)) :=
    hK w'.memory fp ws hlt256 fun i hi => by simpa using hmem i hi
  have hek : execStmt X.oracle X.fields { d1 with world := w' }
      (.letVar hv (.keccak256 (.localVar pv) (.literal (32 * es.length)))) =
      .continue ({ d with
        world := w',
        bindings := bindValue d1.bindings hv (keccakWord (ws.flatMap (wordToBytesBE 32))) } : DenoteState) := by
    rw [exec_letVar (by
      rw [eval_keccak (eval_localVar pv) (eval_literal _), hpv1,
        wordNormalize_eq_of_lt (show 32 * es.length < 2 ^ 256 by omega), ← hlen, hkek])]
  refine ⟨w', ?_, hm64', hcoh', hst', hev',
    ⟨hE'.sender, hE'.this, hE'.origin, hE'.chain, hE'.value, hE'.ts, hE'.bn, hE'.base, hE'.gas, hE'.imm⟩⟩
  rw [keccakEncodeModel, Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow.execStmtList_append,
    Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow.execStmtList_append, halloc]
  dsimp only; rw [hmw]; dsimp only; rw [execStmtList_singleton, hek]

private theorem stmtListEvals_append_res {table : FunctionTable} {ctx : Context} {rt rt1 : Runtime}
    {r : Result} : ∀ {ss1 ss2 : List CStmt},
      StmtListEvals table ctx rt ss1 (.normal rt1) → StmtListEvals table ctx rt1 ss2 r →
      StmtListEvals table ctx rt (ss1 ++ ss2) r
  | [], _, h1, h2 => by
      obtain ⟨n1, hn1⟩ := h1; simp [Stmt.evalList, solidcore_simps] at hn1; cases hn1; exact h2
  | s :: ss1, ss2, h1, h2 => by
      obtain ⟨n1, hn1⟩ := h1
      rw [Stmt.evalList] at hn1
      cases hs : Stmt.eval n1 table ctx rt s with
      | done r0 =>
          cases r0 with
          | error e => rw [hs] at hn1; simp [solidcore_simps] at hn1; cases hn1
          | ok res =>
              cases res with
              | normal rt' =>
                  rw [hs] at hn1; simp [solidcore_simps] at hn1
                  exact stmtListEvals_cons_normal ⟨n1, hs⟩
                    (stmtListEvals_append_res ⟨n1, hn1⟩ h2)
              | _ => rw [hs] at hn1; simp [solidcore_simps] at hn1; cases hn1
      | request _ _ => rw [hs] at hn1; cases hn1

/-- Evaluating the SolidCore body of a pure `keccak256(abi.encode(…))` helper. -/
theorem stmtEvals_keccakEncodeBody {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ps : List BindingDecl} {preSS : List CStmt} {tys : List Ty} {ws : List Nat}
    (hpre : preSS.all (isKeccakHelperPre ps) = true)
    (hfit : List.Forall₂ abiWordFits tys ws)
    (hws : List.Forall₂ (fun p w => rt.lookupLocal? p.name = some (Value.word w) ∧ w < 2 ^ 256) ps ws) :
    StmtEvals table ctx rt
      (.block (preSS ++ [.block [.returnValues
        [.keccak256 (.encode .plain none [] tys (ps.map (fun p => .var p.name)))]]]))
      (.returned rt [Value.fixedBytes 32 (keccakWord (ws.flatMap (wordToBytesBE 32)))]) := by
  have hpush : ∀ (rt0 : Runtime) (x : String), rt0.pushScope.lookupLocal? x = rt0.lookupLocal? x :=
    fun _ _ => by simp [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
  have hpop : ∀ (rt0 : Runtime), rt0.pushScope.popScope = rt0 :=
    fun _ => by simp [Runtime.pushScope, Runtime.popScope]
  have hws1 : List.Forall₂ (fun p w => rt.pushScope.lookupLocal? p.name = some (Value.word w) ∧
      w < 2 ^ 256) ps ws := hws.imp fun _ _ h => by rw [hpush]; exact h
  have h1 := stmtListEvals_keccakHelperPre (table := table) (ctx := ctx) hws1 hpre
  have hlk2 : List.Forall₂ (fun x w => rt.pushScope.pushScope.lookupLocal? x = some (Value.word w))
      (ps.map (·.name)) ws := by
    rw [List.forall₂_map_left_iff]; exact hws1.imp fun _ _ h => by rw [hpush]; exact h.1
  have hke := exprEvals_keccakEncodePlain (ctx := ctx) hfit hlk2
  rw [List.map_map] at hke
  have hret : StmtEvals table ctx rt.pushScope.pushScope (.returnValues
      [.keccak256 (.encode .plain none [] tys (ps.map (fun p => .var p.name)))])
      (.returned rt.pushScope.pushScope [Value.fixedBytes 32 (keccakWord (ws.flatMap (wordToBytesBE 32)))]) :=
    stmtEvals_returnValues (exprReturnListEvals_cons (by intro _ h; cases h) hke
      (exprReturnListEvals_nil ctx _))
  have hblk := stmtEvals_block (stmtListEvals_cons_abrupt (ss := []) hret (by intro _ h; cases h))
  simp only [Result.mapRuntime, hpop] at hblk
  have hout := stmtEvals_block (stmtListEvals_append_res h1
    (stmtListEvals_cons_abrupt (ss := []) hblk (by intro _ h; cases h)))
  simpa [Result.mapRuntime, hpop] using hout

private theorem calleeWordFrame {d0 d : DenoteState} {rt : Runtime} {G : InternalFunction}
    {as : List String} {srcs : List ArgSrc} {tys : List Ty} {frame : Frame}
    (hR : SRel X S d0 d rt) (hps : ParamSrcs G.params srcs) (hnd : (G.params.map (·.name)).Nodup)
    (hlen : G.params.length = srcs.length) (hl : ArgsLinked S as srcs)
    (hfr : G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some frame)
    (hword : ∀ s ∈ srcs, (∀ l, s = .loc l → l.fb32 = false) ∧ (∀ q, s ≠ .ptr q))
    (hfit : List.Forall₂ abiWordFits tys (srcs.map (ArgSrc.val d0 d))) :
    List.Forall₂ (fun p w => ({ rt with locals := [frame] } : Runtime).lookupLocal? p.name =
      some (Value.word w) ∧ w < 2 ^ 256) G.params (srcs.map (ArgSrc.val d0 d)) := by
  have hnd' := zip_fst_nodup hlen hnd
  rw [calleeFrame hR hps hl, Option.some.injEq] at hfr; subst hfr
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
  have hmem : (G.params[i], srcs[i]'(by omega)) ∈ G.params.zip srcs := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  have hlk := frame_lookup_map (key := fun q : BindingDecl × ArgSrc => q.1.name)
    (v := fun q => q.2.cv d0 d) G.returnDefaultBindings hnd' hmem
  have hlenT : tys.length = (srcs.map (ArgSrc.val d0 d)).length := hfit.length_eq
  have hw256 : (srcs.map (ArgSrc.val d0 d))[i] < 2 ^ 256 :=
    abiWordFits_lt256 ((List.forall₂_iff_get.mp hfit).2 i (by omega) hi2)
  have hcv : (srcs[i]'(by omega)).cv d0 d = Value.word ((srcs.map (ArgSrc.val d0 d))[i]) := by
    have ⟨hfb, hnp⟩ := hword (srcs[i]'(by omega)) (List.getElem_mem _)
    cases hs : srcs[i]'(by omega) with
    | loc l => simp [ArgSrc.cv, ArgSrc.val, LocalLink.val, hfb l hs, hs]
    | env ew => simp [ArgSrc.cv, ArgSrc.val, hs]
    | ptr q => exact absurd hs (hnp q)
  refine ⟨?_, hw256⟩
  simp only [Runtime.lookupLocal?, LocalEnv.lookup?, List.get_eq_getElem]
  rw [hlk, hcv]

private theorem keccakEncode_es {d0 d : DenoteState} {pv qv : String} {es : List MExpr}
    {srcs : List ArgSrc} {tys : List Ty}
    (hE0 : List.Forall₂ (fun e s => Denote.evalExpr X.oracle X.fields d e = some (s.val d0 d) ∧
      exprOnlyEnvAndUnwrittenLocals [pv, qv] e = true ∧
      exprOnlyEnvAndUnwrittenLocals [] e = true) es srcs)
    (hfit : List.Forall₂ abiWordFits tys (srcs.map (ArgSrc.val d0 d))) :
    List.Forall₂ (fun e w => Denote.evalExpr X.oracle X.fields d e = some w ∧ w < 2 ^ 256 ∧
      exprOnlyEnvAndUnwrittenLocals [pv, qv] e = true ∧
      exprOnlyEnvAndUnwrittenLocals [] e = true) es (srcs.map (ArgSrc.val d0 d)) := by
  have h256 : List.Forall₂ (fun _ w => w < 2 ^ 256) tys (srcs.map (ArgSrc.val d0 d)) :=
    hfit.imp fun _ _ h => abiWordFits_lt256 h
  have hlT : tys.length = (srcs.map (ArgSrc.val d0 d)).length := h256.length_eq
  rw [List.forall₂_iff_get] at hE0 h256 ⊢
  refine ⟨by simp [hE0.1], fun i hi1 hi2 => ?_⟩
  have h1 := hE0.2 i hi1 (by simp at hi2; exact hi2)
  exact ⟨by simpa using h1.1, h256.2 i (by omega) hi2, h1.2.1, h1.2.2⟩

/-- **`t = g(args)`** where `g` is a pure `keccak256(abi.encode(…))` helper returning `bytes32`. -/
theorem stmtOK_callKeccakEncode {md : Mode} {g t pv qv hv : String} {as : List String}
    {G : InternalFunction} {b : BindingDecl} {srcs : List ArgSrc} {tys : List Ty}
    {preSS : List CStmt} {es : List MExpr} {fp : Nat}
    (hc : CallOK X S g as G srcs (keccakEncodeModel pv qv hv es))
    (hG : G.returns = [b]) (hb : b.ty = Ty.fixedBytes 32)
    (hbody : G.body = .block (preSS ++ [.block [.returnValues
      [.keccak256 (.encode .plain none [] tys (G.params.map (fun p => .var p.name)))]]]))
    (hpre : preSS.all (isKeccakHelperPre G.params) = true)
    (hword : ∀ s ∈ srcs, (∀ l, s = .loc l → l.fb32 = false) ∧ (∀ q, s ≠ .ptr q))
    (ht : S.holdsFB32 t = true) (hfmp : S.fmp = some fp)
    (hlo : 128 ≤ fp) (hhi : fp + 32 * es.length ≤ 18446744073709551615) (hpq : pv ≠ qv)
    (hargsE : ∀ d0 d rt, SRel X S d0 d rt →
      List.Forall₂ (fun e s => Denote.evalExpr X.oracle X.fields d e = some (s.val d0 d) ∧
        exprOnlyEnvAndUnwrittenLocals [pv, qv] e = true ∧
        exprOnlyEnvAndUnwrittenLocals [] e = true) es srcs)
    (htys : List.Forall₂ (fun ty s => ∀ d0 d rt, SRel X S d0 d rt →
      abiWordFits ty (s.val d0 d)) tys srcs)
    (hK : WordEncodeKeccakAgrees X.oracle) :
    StmtOK X S { (S.dropC t).addLocal ⟨hv, t, 256, true⟩ with fmp := some (fp + 32 * es.length) }
      true false md (keccakEncodeModel pv qv hv es) (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, _⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  obtain ⟨hm64, _⟩ := hR.fmp fp hfmp
  have hfit : List.Forall₂ abiWordFits tys (srcs.map (ArgSrc.val d0 d)) := by
    simpa [List.forall₂_map_right_iff] using htys.imp fun _ _ h => h d0 d rt hR
  obtain ⟨w', hmx, hm64', hcoh', hst', hev', hEd'⟩ :=
    exec_keccakEncodeModel (X := X) hm64 hlo hhi hpq (keccakEncode_es (hargsE d0 d rt hR) hfit) hK
  have hbev := stmtEvals_keccakEncodeBody (table := X.table) (ctx := X.ctx) hpre hfit
    (calleeWordFrame hR hc.params hc.nodup hc.len hc.links hfr hword hfit)
  rw [← hbody, ← ctx_checked_eq hc.checked] at hbev
  obtain ⟨w0, hw0⟩ := hR.fb32_of_holds ht
  let hval := keccakWord ((srcs.map (ArgSrc.val d0 d)).flatMap (wordToBytesBE 32))
  have hhlt : hval < 2 ^ 256 := by simp [hval, keccakWord]; exact norm_lt _
  obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.fixedBytes 32 hval) hw0
  refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hbev
    (finish_returned_fb32 hG hb hhlt hw0 hL)) nofun, ?_⟩
  rw [hmx, declsOf_call]
  have hE0 : EnvFixed d0 ({ d with
      world := w', bindings := bindValue (bindValue (bindValue d.bindings pv fp) qv (fp + 32 * es.length)) hv hval } : DenoteState) :=
    ⟨hEd'.sender.trans hR.env.sender, hEd'.this.trans hR.env.this, hEd'.origin.trans hR.env.origin,
     hEd'.chain.trans hR.env.chain, hEd'.value.trans hR.env.value, hEd'.ts.trans hR.env.ts,
     hEd'.bn.trans hR.env.bn, hEd'.base.trans hR.env.base, hEd'.gas.trans hR.env.gas,
     fun n => (hEd'.imm n).trans (hR.env.imm n)⟩
  have hR' := hR.restore (rt' := rt) hmx hc.fresh (fun s hs => by rw [hst']; exact hR.storage s hs)
    hE0 hR.errors hR.imm.1 (hR.logs.congr hev' rfl) (fun hc s hs => by rw [hst']; exact hR.cleanBool hc s hs)
    (some (fp + 32 * es.length)) (fun fp' hfp' => by cases hfp'; exact ⟨hm64', hcoh'⟩)
    S.smallArr (fun s hs => by obtain ⟨h1, h2, h3⟩ := hR.smallArr s hs; exact ⟨by rw [hst']; exact h1, h2, h3⟩)
  exact ⟨rfl, (hR'.assignC (rt := rt) hL hlk).addLocal
    (by simpa [Runtime.lookupLocal?, LocalLink.val, lookupValue_bindValue_same] using hx')
    (by simpa [lookupValue_bindValue_same] using hhlt), Shape.assign hL⟩

/-! ## Checker helpers for `callKeccakEncode` -/

/-- Whether `e` is `.localVar m` or `.param m`. -/
def isVarRead (m : String) : MExpr → Bool
  | .localVar n | .param n => n == m
  | _ => false

theorem eval_of_isVarRead {d : DenoteState} {m : String} {e : MExpr} (h : isVarRead m e = true) :
    Denote.evalExpr X.oracle X.fields d e = some (lookupValue d.bindings m) := by
  cases e with
  | param n => simp only [isVarRead, beq_iff_eq] at h; subst h; exact eval_param n
  | localVar n => simp only [isVarRead, beq_iff_eq] at h; subst h; exact eval_localVar n
  | _ => simp [isVarRead] at h

/-- Extract the word expressions from `mstoreWordStmts pv k es`. -/
def unMstoreWords (pv : String) : Nat → List MStmt → Option (List MExpr)
  | _, [] => some []
  | i, .mstore (.add (.localVar p) (.literal off)) e :: rest =>
      if p == pv && off == 32 * i then
        (unMstoreWords pv (i + 1) rest).map (e :: ·)
      else none
  | _, _ => none

/-- Decidable check that model expression `e` evaluates to `src.val d0 d` (allowing `.localVar`,
    `.param`, and redundant 160-bit/256-bit `bitAnd` masks). -/
def argSrcMatchesExprB (src : ArgSrc) (e : MExpr) : Bool :=
  match src with
  | .loc l =>
      !l.fb32 &&
      (isVarRead l.m e ||
       match e with
       | .bitAnd e' (.literal k) =>
           isVarRead l.m e' &&
           ((k == 2 ^ 160 - 1 && l.bits ≤ 160) || (k == 2 ^ 256 - 1 && l.bits ≤ 256))
       | _ => false)
  | .env w =>
      w.ok &&
      match w, e with
      | .sender, .caller => true
      | .sender, .bitAnd .caller (.literal 1461501637330902918203684832716283019655932542975) => true
      | .self, .contractAddress => true
      | .self, .bitAnd .contractAddress (.literal 1461501637330902918203684832716283019655932542975) => true
      | .lit k, .literal k' => k == k'
      | .imm n, .immutable n' => n == n'
      | _, _ => false
  | .ptr _ => false

/-- Decidable check that `src` satisfies `abiWordFits ty`. -/
def abiWordFitsB (ty : Ty) (src : ArgSrc) : Bool :=
  match ty, src with
  | .uint256, .loc l => !l.fb32 && l.bits ≤ 256
  | .address, .loc l => !l.fb32 && l.bits ≤ 160
  | .bool, .loc l => !l.fb32 && l.bits ≤ 1
  | .uint256, .env w => w.ok
  | .address, .env w => w.ok && (w == .sender || w == .self)
  | .bool, .env w => w.ok && (w == .lit 0 || w == .lit 1)
  | _, _ => false

/-- Decidable check that `args` is `ps.map (fun p => Expr.var p.name)`. -/
def isParamVarListB : List CExpr → List BindingDecl → Bool
  | [], [] => true
  | .var x :: es, p :: ps => x == p.name && isParamVarListB es ps
  | _, _ => false

theorem isParamVarListB_eq : ∀ {es : List CExpr} {ps : List BindingDecl},
    isParamVarListB es ps = true → es = ps.map (fun p => Expr.var p.name)
  | [], [], _ => rfl
  | e :: es, p :: ps, h => by
      cases e <;> simp [isParamVarListB] at h
      rw [h.1, isParamVarListB_eq h.2]; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [isParamVarListB] at h

/-- Extract `(preSS, tys)` from a pure `keccak256(abi.encode(params…))` helper body. -/
def keccakBodyParts? (ps : List BindingDecl) : CStmt → Option (List CStmt × List Ty)
  | .block ss =>
      match ss.reverse with
      | .block [.returnValues [.keccak256 (.encode .plain none [] tys args)]] :: revPre =>
          if isParamVarListB args ps then some (revPre.reverse, tys) else none
      | _ => none
  | _ => none

theorem keccakBodyParts?_eq {ps : List BindingDecl} {s : CStmt} {preSS : List CStmt}
    {tys : List Ty} (h : keccakBodyParts? ps s = some (preSS, tys)) :
    s = .block (preSS ++ [.block [.returnValues
      [.keccak256 (.encode .plain none [] tys (ps.map (fun p => .var p.name)))]]]) := by
  cases s with
  | block ss =>
      simp only [keccakBodyParts?] at h
      split at h
      · rename_i tys' args revPre heq
        split at h
        · rename_i hargs
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [isParamVarListB_eq hargs] at heq
          have hrev := congrArg List.reverse heq
          simp only [List.reverse_reverse, List.reverse_cons] at hrev
          rw [hrev]
        · cases h
      · cases h
  | _ => simp [keccakBodyParts?] at h

private theorem envW_lt256 (d0 : DenoteState) {w : EnvW} (hw : w.ok = true) :
    w.val d0 < 2 ^ 256 := by
  have h160 : 2 ^ 160 < 2 ^ 256 := by decide
  cases w with
  | sender =>
      have h := d0.world.sender.isLt; unfold Verity.Core.ADDRESS_MODULUS at h
      simp only [EnvW.val]; omega
  | self =>
      have h := d0.world.thisAddress.isLt; unfold Verity.Core.ADDRESS_MODULUS at h
      simp only [EnvW.val]; omega
  | lit k => simp only [EnvW.ok, decide_eq_true_eq] at hw; exact hw
  | imm n => exact (d0.immutable n).isLt

theorem abiWordFitsList_of_B {S : DScope} :
    ∀ {as : List String} {tys : List Ty} {srcs : List ArgSrc},
      ArgsLinked S as srcs →
      tys.length = srcs.length →
      (tys.zip srcs).all (fun p => abiWordFitsB p.1 p.2) = true →
      List.Forall₂ (fun ty s => ∀ d0 d rt, SRel X S d0 d rt → abiWordFits ty (s.val d0 d)) tys srcs
  | [], [], [], _, _, _ => .nil
  | a :: as, ty :: tys, s :: srcs, hL, hlen, hall => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      cases s with
      | ptr _ => cases ty <;> simp [abiWordFitsB] at hall
      | loc l =>
          refine .cons (fun d0 d rt hR => ?_)
            (abiWordFitsList_of_B hL.2.2 (by simp at hlen; omega) hall.2)
          have hb := (hR.locals l hL.1).2
          have h := hall.1
          cases ty with
          | uint256 =>
              simp [abiWordFitsB] at h
              exact Or.inl ⟨rfl, Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) h.2)⟩
          | address =>
              simp [abiWordFitsB] at h
              exact Or.inr (Or.inl ⟨rfl, Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) h.2)⟩)
          | bool =>
              simp [abiWordFitsB] at h
              exact Or.inr (Or.inr ⟨rfl, Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) h.2)⟩)
          | _ => simp [abiWordFitsB] at h
      | env w =>
          refine .cons (fun d0 d rt hR => ?_)
            (abiWordFitsList_of_B hL.2.2 (by simp at hlen; omega) hall.2)
          have h := hall.1
          cases ty with
          | uint256 =>
              simp [abiWordFitsB] at h
              exact Or.inl ⟨rfl, envW_lt256 d0 h⟩
          | address =>
              simp [abiWordFitsB] at h
              rcases h.2 with rfl | rfl
              · exact Or.inr (Or.inl ⟨rfl, d0.world.sender.isLt⟩)
              · exact Or.inr (Or.inl ⟨rfl, d0.world.thisAddress.isLt⟩)
          | bool =>
              simp [abiWordFitsB] at h
              rcases h.2 with rfl | rfl <;> exact Or.inr (Or.inr ⟨rfl, by simp [ArgSrc.val, EnvW.val]⟩)
          | _ => simp [abiWordFitsB] at h
  | [], _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, [], [], _, _, _ => by cases ‹ArgsLinked _ _ _›
  | [], _, _ :: _, hL, _, _ => by cases hL
  | _ :: _, [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], hL, _, _ => by cases hL

private theorem eval_bitAnd_mask {d : DenoteState} {e : MExpr} {v k : Nat}
    (he : Denote.evalExpr X.oracle X.fields d e = some v) (hv : v < 2 ^ k) (hk : k ≤ 256) :
    Denote.evalExpr X.oracle X.fields d (.bitAnd e (.literal (2 ^ k - 1))) = some v := by
  have hm : 2 ^ k - 1 < 2 ^ 256 := by
    have : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) hk
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hk)
  rw [eval_bitAnd he (eval_literal _), wordNormalize_eq_of_lt hm, uint256_and_val hv256 hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]

private theorem eval_of_argSrcMatch_loc {d0 d : DenoteState} {rt : Runtime} {l : LocalLink}
    {e : MExpr} (hR : SRel X S d0 d rt) (hl : l ∈ S.locals)
    (hm : argSrcMatchesExprB (.loc l) e = true) :
    Denote.evalExpr X.oracle X.fields d e = some (lookupValue d.bindings l.m) := by
  have hb := (hR.locals l hl).2
  simp only [argSrcMatchesExprB, Bool.and_eq_true, Bool.or_eq_true] at hm
  rcases hm.2 with hr | hm2
  · exact eval_of_isVarRead hr
  · cases e with
    | bitAnd e' m =>
        cases m with
        | literal k =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm2
            rcases hm2.2 with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
            · exact eval_bitAnd_mask (eval_of_isVarRead hm2.1)
                (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hle)) (by omega)
            · exact eval_bitAnd_mask (eval_of_isVarRead hm2.1)
                (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hle)) (by omega)
        | _ => simp at hm2
    | _ => simp at hm2

private theorem eval_of_argSrcMatch_env {d0 d : DenoteState} {rt : Runtime} {w : EnvW}
    {e : MExpr} (hR : SRel X S d0 d rt) (hm : argSrcMatchesExprB (.env w) e = true) :
    Denote.evalExpr X.oracle X.fields d e = some (w.val d0) := by
  have h160m : (1461501637330902918203684832716283019655932542975 : Nat) = 2 ^ 160 - 1 := by decide
  simp only [argSrcMatchesExprB, Bool.and_eq_true] at hm
  cases w with
  | sender =>
      cases e with
      | caller => exact congrArg some hR.env.sender
      | bitAnd e1 e2 =>
          cases e1 with
          | caller =>
              cases e2 with
              | literal k =>
                  have hk : k = 1461501637330902918203684832716283019655932542975 := by
                    by_cases h : k = 1461501637330902918203684832716283019655932542975; exact h; simp [h] at hm
                  subst hk; rw [h160m]
                  exact eval_bitAnd_mask (congrArg some hR.env.sender) d0.world.sender.isLt (by omega)
              | _ => simp at hm
          | _ => simp at hm
      | _ => simp at hm
  | self =>
      cases e with
      | contractAddress => exact congrArg some hR.env.this
      | bitAnd e1 e2 =>
          cases e1 with
          | contractAddress =>
              cases e2 with
              | literal k =>
                  have hk : k = 1461501637330902918203684832716283019655932542975 := by
                    by_cases h : k = 1461501637330902918203684832716283019655932542975; exact h; simp [h] at hm
                  subst hk; rw [h160m]
                  exact eval_bitAnd_mask (congrArg some hR.env.this) d0.world.thisAddress.isLt (by omega)
              | _ => simp at hm
          | _ => simp at hm
      | _ => simp at hm
  | lit k =>
      cases e with
      | literal k' =>
          simp only [EnvW.ok, decide_eq_true_eq, beq_iff_eq] at hm
          rw [← hm.2, eval_literal, wordNormalize_eq_of_lt hm.1]; rfl
      | _ => simp at hm
  | imm n =>
      cases e with
      | immutable n' =>
          simp only [beq_iff_eq] at hm; rw [← hm.2]; exact congrArg some (hR.env.imm n)
      | _ => simp at hm

theorem argSrcs_eval_of_match {S : DScope} {pv qv : String} :
    ∀ {as : List String} {srcs : List ArgSrc} {es : List MExpr},
      ArgsLinked S as srcs →
      es.length = srcs.length →
      (srcs.zip es).all (fun p => argSrcMatchesExprB p.1 p.2) = true →
      es.all (fun e => exprOnlyEnvAndUnwrittenLocals [pv, qv] e &&
        exprOnlyEnvAndUnwrittenLocals [] e) = true →
      ∀ d0 d rt, SRel X S d0 d rt →
        List.Forall₂ (fun e s => Denote.evalExpr X.oracle X.fields d e = some (s.val d0 d) ∧
          exprOnlyEnvAndUnwrittenLocals [pv, qv] e = true ∧
          exprOnlyEnvAndUnwrittenLocals [] e = true) es srcs
  | [], [], [], _, _, _, _, _, _, _, _ => .nil
  | a :: as, s :: srcs, e :: es, hL, hlen, hmatch, hall, d0, d, rt, hR => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hmatch hall
      cases s with
      | ptr _ => simp [argSrcMatchesExprB] at hmatch
      | loc l =>
          exact .cons ⟨eval_of_argSrcMatch_loc hR hL.1 hmatch.1, hall.1.1, hall.1.2⟩
            (argSrcs_eval_of_match hL.2.2 (by simp at hlen; omega) hmatch.2 hall.2 d0 d rt hR)
      | env w =>
          exact .cons ⟨eval_of_argSrcMatch_env hR hmatch.1, hall.1.1, hall.1.2⟩
            (argSrcs_eval_of_match hL.2.2 (by simp at hlen; omega) hmatch.2 hall.2 d0 d rt hR)
  | [], [], _ :: _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, hL, _, _, _, _, _, _, _ => by cases hL
  | _ :: _, [], _, hL, _, _, _, _, _, _, _ => by cases hL
  | _ :: _, _ :: _, [], _, hlen, _, _, _, _, _, _ => by simp at hlen

theorem argSrcs_word_of_match :
    ∀ {srcs : List ArgSrc} {es : List MExpr},
      es.length = srcs.length →
      (srcs.zip es).all (fun p => argSrcMatchesExprB p.1 p.2) = true →
      ∀ s ∈ srcs, (∀ l, s = .loc l → l.fb32 = false) ∧ (∀ q, s ≠ .ptr q)
  | [], _, _, _, _, hs => by cases hs
  | s :: srcs, e :: es, hlen, hmatch, s', hs' => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hmatch
      rcases List.mem_cons.mp hs' with rfl | hmem
      · cases s' with
        | ptr _ => simp [argSrcMatchesExprB] at hmatch
        | loc l =>
            have hfb := (Bool.and_eq_true _ _ |>.mp hmatch.1).1
            constructor
            · intro _ hl; cases hl; simpa using hfb
            · intro _ h; cases h
        | env _ => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      · exact argSrcs_word_of_match (by simp at hlen; omega) hmatch.2 s' hmem
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

end VeritySolidCore.Direct
