import VeritySolidCore.Direct.LocalRules
import VeritySolidCore.Direct.EventEncoding
import VeritySolidCore.Direct.EventRules

/-!
# Direct rules for `bytes32`-tagged locals, casts, and mapping keys

* `exprEvals_castFB32`: `CastKind.fixedBytes 32` of a 32-byte word `w < 2^256` wraps it into
  `Value.fixedBytes 32 w`.
* `resolveStoragePathSlot_mapping_fb32`: a `mapping(bytes32 => V)` hashes `Value.fixedBytes 32 k`
  as `mappingStorageSlot slot k` (shift 0 for 32 bytes).
* `slotOK_mappingFB32`: mapping slot step keyed by a `bytes32`-linked local (directly or through
  one `letVar` prelude).
* `stmtOK_declBindFB32`: `bytes32 x = bytes32(ce)` against `pre ++ [.letVar m e]` binds `x` as a
  `bytes32`-tagged `LocalLink`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

theorem wordToBytesBE_len (n v : Nat) : (wordToBytesBE n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [wordToBytesBE, ih]

theorem wordToBytesBE_map_normByte (n v : Nat) :
    (wordToBytesBE n v).map normByte = wordToBytesBE n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
      simp only [wordToBytesBE, List.map_append, List.map_cons, List.map_nil, ih]
      have h : normByte (normByte v) = normByte v := by
        simp [normByte, SolidCore.Solidity.Shared.Account.byte]
      rw [h]

theorem fixedBytesCast32_word {w : Word} (hw : w < 2 ^ 256) :
    fixedBytesCast? 32 32 w = Except.ok (Value.fixedBytes 32 w) := by
  have htake : List.take 32 (wordToBytesBE 32 w) = wordToBytesBE 32 w :=
    List.take_of_length_le (by rw [wordToBytesBE_len])
  have hb := bytesToWordBE_wordToBytesBE hw
  simp only [SolidCore.Solidity.Source.wordBytes] at hb
  simp [fixedBytesCast?, SolidCore.Solidity.Source.wordBytes, bytesPrefixRightPadded,
    wordToBytesBE_map_normByte, htake, wordToBytesBE_len, hb]

/-- `CastKind.fixedBytes 32` of a word `< 2^256` wraps it into `Value.fixedBytes 32 w`. -/
theorem exprEvals_castFB32 {ctx : Context} {rt : Runtime} {ce : CExpr} {w : Word}
    (hw : w < 2 ^ 256) (h : ExprEvals ctx rt ce (Value.word w) rt) :
    ExprEvals ctx rt (SolidCore.Solidity.Source.Expr.castOp (CastKind.fixedBytes 32) 32 ce)
      (Value.fixedBytes 32 w) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [SolidCore.Solidity.Source.Expr.orderFuel] at hf; omega⟩
  have hg : SolidCore.Solidity.Source.Expr.orderFuel ce < g := by
    simp [SolidCore.Solidity.Source.Expr.orderFuel] at hf; omega
  rw [SolidCore.Solidity.Source.Expr.evalFuel]
  have hex : (Value.word w).expectWord = .ok w := by
    simp [Value.expectWord, norm_of_lt hw]
  simp [h g hg, hex, fixedBytesCast32_word hw, solidcore_simps]

theorem resolveStoragePathSlot_mapping_fb32 (st : State) {slot k : Word} {lay : StorageLayout}
    (hk : k < 2 ^ 256) :
    State.resolveStoragePathSlot st slot (.mapping (.fixedBytes 32) lay) [Value.fixedBytes 32 k] =
      .ok (mappingStorageSlot slot k, lay) := by
  have hco : coerceMappingKeyWordAs (.fixedBytes 32) (Value.fixedBytes 32 k) = .ok k := by
    simp [coerceMappingKeyWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
      norm_of_lt hk, normWord_of_lt hk, solidcore_simps]
  have hpre : normWord ((SolidCore.Solidity.Shared.norm k % (2 ^ (8 * 32))) *
      2 ^ (8 * (SolidCore.Solidity.Source.wordBytes - 32))) = k := by
    rw [norm_of_lt hk, show 2 ^ (8 * 32) = 2 ^ 256 by rfl, Nat.mod_eq_of_lt hk]
    simp [SolidCore.Solidity.Source.wordBytes, normWord_of_lt hk]
  simp only [State.resolveStoragePathSlot, mappingStorageSlotForKey, hco, hpre, solidcore_simps]

/-- A mapping keyed by `bytes32`, using a `fb32`-linked local (possibly through a `letVar`). -/
theorem slotOK_mappingFB32 {pre kpre : List MStmt} {eb ek : MExpr} {cp : CExpr} {p : PtrLink}
    {lay : StorageLayout} {l : LocalLink} {t : String}
    (hb : SlotOK X S pre eb cp p (.mapping (.fixedBytes 32) lay))
    (hl : l ∈ S.locals) (hfb : l.fb32 = true) (hlb : l.bits ≤ 256)
    (hk : ∀ d0 d rt, SRel X S d0 d rt →
      ∃ d', execStmtList X.oracle X.fields d kpre = .continue d' ∧ SRel X S d0 d' rt ∧
        evalExpr X.oracle X.fields d' ek = some (lookupValue d.bindings l.m))
    (hsb : exprOnlyEnvAndUnwrittenLocals [] eb = true)
    (hsk : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars kpre) eb = true)
    (ht : t ∉ S.mnames) (hK : MappingKeccakAgrees X.oracle) :
    SlotOK X S (pre ++ kpre ++ mappingSlotTail t ek eb) (.localVar t)
      (SolidCore.Solidity.Source.Expr.index cp (SolidCore.Solidity.Source.Expr.var l.c)) p lay := by
  refine ⟨PtrPath.index hb.1, fun d0 d rt hR => ?_⟩
  obtain ⟨d', s, idxs, hx, hR', he, hs, hpr, hres⟩ := hb.2 d0 d rt hR
  obtain ⟨d'', hx0, hR'', hek⟩ := hk d0 d' rt hR'
  have he' : evalExpr X.oracle X.fields d'' eb = some s :=
    (eval_stable hR' hR'' hx0 hsk).trans he
  have hvk' : lookupValue d'.bindings l.m < 2 ^ 256 := pow_mono_lt (hR'.locals l hl).2 hlb
  refine ⟨_, mappingStorageSlot s (lookupValue d'.bindings l.m),
    idxs ++ [Value.fixedBytes 32 (lookupValue d'.bindings l.m)],
    by rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx, hx0]),
      mappingSlotTail_exec hek he' hsb hvk' hs hK],
    ((hR''.mstore 0 _ (by omega)).mstore 32 s (by omega)).bind _ ht, by rw [eval_localVar, lookupValue_bindValue_eq],
    mappingStorageSlot_lt _ _, pathResolves_index hpr (hR'.local_eval_fb32 hl hfb), ?_⟩
  rw [resolveStoragePathSlot_snoc _ _ hres]
  exact resolveStoragePathSlot_mapping_fb32 _ hvk'

/-- **`bytes32 x = bytes32(ce);`** against `pre ++ [.letVar m e]`, binding `x` as a `fb32` local. -/
theorem stmtOK_declBindFB32 {md : Mode} {x m : String} {pre : List MStmt} {e : MExpr} {ce : CExpr}
    {bits : Nat} (h : ExprOK X S pre e ce bits true) (hb : bits ≤ 256)
    (hx : x ∉ S.cnames) (hm : m ∉ S.mnames) :
    StmtOK X S (S.addLocal ⟨m, x, bits, true⟩) true false md (pre ++ [.letVar m e])
      (.varDecl (.fixedBytes 32) x (some (.castOp (.fixedBytes 32) 32 ce))) := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ := h.cont hR
  have hv256 := pow_mono_lt hvb hb
  have hcast := exprEvals_castFB32 hv256 hce
  have hco : (Ty.fixedBytes 32).coerceValue? (Value.fixedBytes 32 v) =
      some (Value.fixedBytes 32 v) := by simp [Ty.coerceValue?, normWord_of_lt hv256]
  refine ⟨_, stmtEvals_varDecl_some hcast hco, ?_⟩
  rw [execStmtList_append_continue _ hx1, execStmtList_singleton, exec_letVar hv]
  exact ⟨rfl, ((hR1.bind v hm).declare _ hx).addLocal
    (by simp [LocalLink.val, lookup_declareLocal])
    (by simpa [lookupValue_bindValue_eq] using hvb), shape_declareLocal _ hR1.frames⟩

/-! ## Multi-value entry returns -/

theorem retList_of_forall2 {ctx : Context} {rt : Runtime} {S : DScope} {d0 d : DenoteState}
    (hR : SRel X S d0 d rt) :
    ∀ {ces : List CExpr} {ws : List Nat},
      (∀ ce ∈ ces, ∀ x, ce = .var x → S.holdsWord x = true) →
      List.Forall₂ (fun ce w => ExprEvals ctx rt ce (Value.word w) rt) ces ws →
      ExprReturnListEvals ctx rt ces (ws.map Value.word) rt
  | [], [], _, .nil => exprReturnListEvals_nil ctx rt
  | ce :: ces, w :: ws, hvar, .cons h1 hs =>
      exprReturnListEvals_cons
        (fun x hx => by
          obtain ⟨w0, hw0⟩ := hR.word_of_holds (hvar ce (List.mem_cons_self ..) x hx)
          exact lookupMemoryRef_word hw0)
        h1 (retList_of_forall2 hR (fun c hc => hvar c (List.mem_cons_of_mem _ hc)) hs)

theorem wordsMatch_of_fit : ∀ {bs ws : List Nat}, WordsFit bs ws →
    WordsMatch (bs.map (·, 0)) ws ws
  | [], [], _ => trivial
  | b :: bs, w :: ws, ⟨hw, hf⟩ => ⟨hw, by simp, wordsMatch_of_fit hf⟩

theorem map_wordNormalize_of_fit : ∀ {bs ws : List Nat}, WordsFit bs ws →
    (∀ b ∈ bs, b ≤ 256) → ws.map wordNormalize = ws
  | [], [], _, _ => rfl
  | b :: bs, w :: ws, ⟨hw, hf⟩, hle => by
      simp [wordNormalize_eq_of_lt (pow_mono_lt hw (hle b (List.mem_cons_self ..))),
        map_wordNormalize_of_fit hf (fun b' hb' => hle b' (List.mem_cons_of_mem _ hb'))]

/-- **`return (e₁, …, eₖ)`** of multiple word-typed values at an entry point. -/
theorem stmtOK_returnMany {pre : List MStmt} {es : List MExpr} {ces : List CExpr} {bs : List Nat}
    (h : ExprsOK X S pre es ces bs) (hb : ∀ b ∈ bs, b ≤ 256)
    (hvar : ∀ ce ∈ ces, ∀ x, ce = .var x → S.holdsWord x = true) :
    StmtOK X S S false false (.entry (bs.map (·, 0))) (pre ++ [.returnValues es])
      (.returnValues ces) := by
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, ws, hl, hfit, hces⟩ := h d0 d rt hR
  refine ⟨_, stmtEvals_returnValues (retList_of_forall2 hR1 hvar hces), ?_⟩
  rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_returnValues hl]
  exact ⟨rfl, ws, ws, congrArg some (map_wordNormalize_of_fit hfit hb), rfl, wordsMatch_of_fit hfit,
    hR1.storage, hR1.logs⟩

/-- SolidCore's parameter re-cleanup `x := uintCleanup n x` on an environment-word local. -/
theorem stmtOK_selfCleanupEnv {md : Mode} {x : String} {w : EnvW} {n : Nat}
    (he : (x, w) ∈ S.envs) (hw : w.ok = true) (h0 : 0 < n) (hn : n ≤ 256) (hb : w.bits ≤ n) :
    StmtOK X S S true false md []
      (.assign (LValue.var x) (.castOp CastKind.uintCleanup n (.var x))) := by
  intro d0 d rt hR
  exact ⟨_, stmtEvals_selfCleanupN h0 hn (pow_mono_lt (EnvW.val_lt d0 hw) hb) (hR.envs _ he),
    by rw [execStmtList_nil]; exact ⟨rfl, hR, Shape.refl _ _⟩⟩

end VeritySolidCore.Direct
