import VeritySolidCore.Direct.KeccakEncodeRules
import VeritySolidCore.Direct.Entry

/-!
# Direct entry checker for constant dynamic `string` / `bytes` return views

Certifies zero-argument non-payable views whose SolidCore body is
`return <byteArray literal>;` (with return type `Ty.bytesCalldata`) against the
Verity model's 10-statement free-memory-pointer allocation, big-endian word
stores, and `Stmt.returnBytes "_verity_memret_..."`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.CompilationModel.PhysicalMemory
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-- Extract the constant byte list from a single-return `byteArray` SolidCore body. -/
def constByteArrayBody? (rname : String) : CStmt → Option (List Nat)
  | .returnValues [.byteArray bs] => some bs
  | .block [.returnValues [.byteArray bs]] => some bs
  | .block [.memoryLocalize .bytesCalldata nm, .block [.returnValues [.byteArray bs]]] =>
      if nm == rname then some bs else none
  | _ => none

/-- Extract the literal words from `mstoreWordStmts pv k (ws.map .literal)`. -/
def unMstoreLitWords (pv : String) : Nat → List MStmt → Option (List Nat)
  | _, [] => some []
  | k, .mstore (.add (.localVar p) (.literal off)) (.literal w) :: rest =>
      if p == pv && off == 32 * k then
        (unMstoreLitWords pv (k + 1) rest).map (w :: ·)
      else none
  | _, _ => none

private theorem unMstoreLitWords_eq {pv : String} :
    ∀ {k : Nat} {ms : List MStmt} {ws : List Nat},
    unMstoreLitWords pv k ms = some ws → ms = mstoreWordStmts pv k (ws.map Compiler.CompilationModel.Expr.literal)
  | k, ms, ws, h => by
      unfold unMstoreLitWords at h
      split at h
      · cases h; rfl
      · rename_i p off w rest
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          cases h' : unMstoreLitWords p (k + 1) rest with
          | none => simp [h'] at h
          | some ws' =>
              simp only [h', Option.map_some, Option.some.injEq] at h
              subst h
              exact congrArg _ (unMstoreLitWords_eq h')
        · cases h
      · cases h

/-- The model's canonical statement sequence for returning a constant byte array. -/
def constStringModel (pv qv pref : String) (len : Nat) (ws : List Nat) : List MStmt :=
  .mstore (.literal 64) (.literal 128) ::
    allocFmpStmts pv qv (32 * ws.length) ++
    mstoreWordStmts pv 0 (ws.map .literal) ++
    [ .letVar (pref ++ "_data_offset") (.localVar pv),
      .letVar (pref ++ "_length") (.literal len),
      .returnBytes pref ]

/-- Expected ABI return word list produced by `Stmt.returnBytes`. -/
def constStringWords (len : Nat) (ws : List Nat) : List Nat :=
  let wc := (len + 31) / 32
  let padded := (List.range wc).map fun idx =>
    let raw := ws.getD idx 0
    if idx + 1 == wc && len % 32 != 0 then
      let shift := 8 * (32 - len % 32)
      (raw / (2 ^ shift)) * (2 ^ shift)
    else raw
  32 :: len :: padded

private def isBytesCalldataRet : List BindingDecl → Bool
  | [b] => !b.isStorageRef && (match b.ty with | .bytesCalldata => true | _ => false)
  | _ => false

private def chkTail (pv pref : String) (len : Nat) : List MStmt → Bool
  | [.letVar o (.localVar p), .letVar l (.literal n), .returnBytes r] =>
      o == pref ++ "_data_offset" && p == pv && l == pref ++ "_length" && n == len && r == pref
  | _ => false

private theorem chkTail_eq {pv pref : String} {len : Nat} {ms : List MStmt}
    (h : chkTail pv pref len ms = true) :
    ms = [.letVar (pref ++ "_data_offset") (.localVar pv),
      .letVar (pref ++ "_length") (.literal len), .returnBytes pref] := by
  unfold chkTail at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl
  · cases h

private def chkHead (pv qv : String) (sz : Nat) : List MStmt → Bool
  | [ .mstore (.literal 64) (.literal 128),
      .letVar p1 (.mload (.literal 64)),
      .letVar q1 (.add (.localVar p2) (.literal s1)),
      .ite (.le (.localVar q2) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
      .ite (.ge (.localVar q3) (.localVar p3)) [] [.panicCode (.literal 65)],
      .mstore (.literal 64) (.localVar q4) ] =>
      p1 == pv && p2 == pv && p3 == pv && q1 == qv && q2 == qv && q3 == qv && q4 == qv && s1 == sz
  | _ => false

private theorem chkHead_eq {pv qv : String} {sz : Nat} {ms : List MStmt}
    (h : chkHead pv qv sz ms = true) :
    ms = .mstore (.literal 64) (.literal 128) :: allocFmpStmts pv qv sz := by
  unfold chkHead at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl
  · cases h

/-- **Checker** for constant `string` / `bytes` return views. -/
def chkConstString (pv qv pref : String) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match constByteArrayBody? ((cfn.returns.head?.map (·.name)).getD "") cfn.body with
  | none => false
  | some bs =>
      let wc := (bs.length + 31) / 32
      match unMstoreLitWords pv 0 ((body.drop 6).take wc) with
      | none => false
      | some ws =>
          cfn.params.isEmpty && !cfn.payable && isBytesCalldataRet cfn.returns &&
            pref.startsWith "_verity_memret_" && pv != qv &&
            decide (128 + 32 * wc ≤ 18446744073709551615) && decide (bs.length < 2 ^ 256) &&
            ws.length == wc && ws.all (fun w => decide (w < 2 ^ 256)) &&
            chkHead pv qv (32 * wc) (body.take 6) &&
            chkTail pv pref bs.length (body.drop (6 + wc)) &&
            (ABI.encodeValues? [Ty.bytesCalldata] [Value.bytes (bs.map normByte)] ==
              some (((constStringWords bs.length ws).flatMap wordBytes).map UInt8.toNat))

/-- **Generator** for constant `string` / `bytes` return views. -/
def genConstString (body : List MStmt) (cfn : FunctionDef) : Option (String × String × String) := do
  let rname := (cfn.returns.head?.map (·.name)).getD ""
  let _ ← constByteArrayBody? rname cfn.body
  let pv ← match body[1]? with | some (Compiler.CompilationModel.Stmt.letVar x _) => some x | _ => none
  let qv ← match body[2]? with | some (Compiler.CompilationModel.Stmt.letVar x _) => some x | _ => none
  let pref ← match body.getLast? with | some (Compiler.CompilationModel.Stmt.returnBytes p) => some p | _ => none
  if chkConstString pv qv pref body cfn then some (pv, qv, pref) else none

private theorem exec_mstore64_128 {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} :
    execStmt oracle fields d (.mstore (.literal 64) (.literal 128)) =
      .continue { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128) } := by
  have h64 : Denote.evalExpr oracle fields d (.literal 64) = some 64 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have h128 : Denote.evalExpr oracle fields d (.literal 128) = some 128 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  rw [exec_mstore h64 h128]

private theorem eval_litWords {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} :
    ∀ {ws : List Nat}, (∀ w ∈ ws, w < 2 ^ 256) →
    List.Forall₂ (fun e w => Denote.evalExpr oracle fields d e = some w ∧ w < 2 ^ 256 ∧
      exprOnlyEnvAndUnwrittenLocals [] e = true) (ws.map .literal) ws
  | [], _ => .nil
  | w :: ws, hw =>
      have hw0 : w < 2 ^ 256 := hw w (by simp)
      .cons ⟨by rw [eval_literal, wordNormalize_eq_of_lt hw0], hw0, rfl⟩
        (eval_litWords fun x hx => hw x (by simp [hx]))

private theorem returnBytesWords_eq_const {sel : Nat} {cd : List Nat}
    {mem : Nat → Verity.Core.Uint256} {len : Nat} {ws : List Nat}
    (hlen : ws.length = (len + 31) / 32) (hlen256 : len < 2 ^ 256)
    (hhi : 128 + 32 * ws.length ≤ 18446744073709551615)
    (hmem : ∀ i (hi : i < ws.length), (mem (128 + 32 * i)).val = ws[i]) :
    returnBytesWords sel cd mem true 128 len = constStringWords len ws := by
  simp only [returnBytesWords, constStringWords, List.cons.injEq, true_and]
  refine ⟨wordNormalize_eq_of_lt hlen256, List.map_congr_left fun idx hidx => ?_⟩
  have hi : idx < ws.length := by rw [hlen]; exact List.mem_range.mp hidx
  have hlt : 128 + 32 * idx < 2 ^ 256 := by omega
  simp only [wordNormalize_eq_of_lt hlt, ↓reduceIte, hmem idx hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

private theorem exec_constStringTail {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {pv pref : String} {len : Nat} {ws : List Nat}
    (hpv : lookupValue d.bindings pv = 128)
    (hpre : pref.startsWith "_verity_memret_" = true)
    (hlen : ws.length = (len + 31) / 32) (hlen256 : len < 2 ^ 256)
    (hhi : 128 + 32 * ws.length ≤ 18446744073709551615)
    (hmem : ∀ i (hi : i < ws.length), (d.world.memory (128 + 32 * i)).val = ws[i]) :
    ∃ d' : DenoteState, execStmtList oracle fields d
        [.letVar (pref ++ "_data_offset") (.localVar pv),
         .letVar (pref ++ "_length") (.literal len), .returnBytes pref] = .stop d' ∧
      d'.observedStop = false ∧ d'.observedReturnWords = some (constStringWords len ws) ∧
      d'.world.storageWords = d.world.storageWords ∧ d'.world.events = d.world.events := by
  let b2 := bindValue (bindValue d.bindings (pref ++ "_data_offset") 128) (pref ++ "_length") len
  have hne' : (pref ++ "_length" == pref ++ "_data_offset") = false :=
    beq_false_of_ne (by intro h; simp at h)
  have hdyn : dynamicArrayBinding? b2 pref = some (128, len) := by
    simp [b2, dynamicArrayBinding?, DynamicAbi.dynamicArrayBinding?,
      DynamicAbi.dynamicArrayBinding?.lookupBinding?, bindValue, toString, hne']
  let d' : DenoteState :=
    { d with bindings := b2, observedReturnWords := some (constStringWords len ws), observedStop := false }
  refine ⟨d', ?_, rfl, rfl, rfl, rfl⟩
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, hpv])]
  dsimp only; rw [execStmtList_cons, exec_letVar (by rw [eval_literal, wordNormalize_eq_of_lt hlen256])]
  dsimp only; rw [execStmtList_singleton]; dsimp only [execStmt]
  rw [hdyn]; dsimp only
  rw [hpre, returnBytesWords_eq_const hlen hlen256 hhi hmem]

private theorem exec_constStringModel {oracle : DenoteOracle} {fields : List Field}
    {P : Contract} {table : FunctionTable} {ctx : Context}
    {d : DenoteState} {pv qv pref : String} {len : Nat} {ws : List Nat}
    (hpq : pv ≠ qv) (hpre : pref.startsWith "_verity_memret_" = true)
    (hlen : ws.length = (len + 31) / 32) (hlen256 : len < 2 ^ 256)
    (hhi : 128 + 32 * ws.length ≤ 18446744073709551615)
    (hws : ∀ w ∈ ws, w < 2 ^ 256) :
    ∃ d' : DenoteState, execStmtList oracle fields d (constStringModel pv qv pref len ws) = .stop d' ∧
      d'.observedStop = false ∧ d'.observedReturnWords = some (constStringWords len ws) ∧
      d'.world.storageWords = d.world.storageWords ∧ d'.world.events = d.world.events := by
  let X : DCtx := ⟨oracle, fields, [], P, ctx, table, {}, [], [], [], false, false⟩
  let d0 : DenoteState := { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128) }
  have hm64_0 : (d0.world.memory 64).val = 128 := by
    change ((d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128)).memory 64).val = 128
    rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt (by decide)
  have halloc := exec_allocFmp (X := X) (d := d0) (pv := pv) (qv := qv) (sz := 32 * ws.length) hm64_0 hhi hpq
  let d1 : DenoteState := { d0 with
    world := d0.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (128 + 32 * ws.length)),
    bindings := bindValue (bindValue d0.bindings pv 128) qv (128 + 32 * ws.length) }
  have hpv1 : lookupValue d1.bindings pv = 128 := by
    rw [show d1.bindings = bindValue (bindValue d0.bindings pv 128) qv (128 + 32 * ws.length) from rfl,
      lookupValue_bindValue_ne _ _ hpq, lookupValue_bindValue_eq]
  have hm64_1 : (d1.world.memory 64).val = 128 + 32 * ws.length := by
    change ((d0.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat (128 + 32 * ws.length))).memory 64).val = _
    rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt (by omega)
  have h128hi : 128 + 32 * (0 + (ws.map Compiler.CompilationModel.Expr.literal).length) < 2 ^ 256 := by
    simp only [Nat.zero_add, List.length_map]; omega
  obtain ⟨w', hmw, _, _, hst', hev', _, _, hmem⟩ :=
    mstoreWords_exec (X := X) (k := 0) (d := d1) hpv1 hm64_1
      (writePhysicalMemoryWord_coherent _ _ _) (by decide) h128hi
      (eval_litWords (oracle := oracle) (fields := fields) (d := d1) hws)
  obtain ⟨d', htail, hstop, hret, hst2, hev2⟩ :=
    exec_constStringTail (oracle := oracle) (fields := fields) (d := { d1 with world := w' })
      hpv1 hpre hlen hlen256 hhi (fun i hi => by simpa using hmem i hi)
  refine ⟨d', ?_, hstop, hret, hst2.trans hst', hev2.trans hev'⟩
  rw [constStringModel, List.cons_append, List.cons_append, execStmtList_cons, exec_mstore64_128]
  dsimp only; rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow.execStmtList_append,
    Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow.execStmtList_append, halloc]
  dsimp only; rw [hmw]; dsimp only; exact htail

private theorem localizeBytes_entry {ctx : Context} {cs : State} {r : BindingDecl}
    (hsr : r.isStorageRef = false) (hty : r.ty = .bytesCalldata) :
    ∃ rt' : Runtime, (entryRuntime ctx cs [r.defaultBinding]).pushScope.localizeMemoryLocal
        .bytesCalldata r.name = some rt' ∧ rt'.state = (entryRuntime ctx cs [r.defaultBinding]).state := by
  cases r with | mk nm ty sr =>
    dsimp only at hsr hty; subst hsr; subst hty
    let b : BindingDecl := ⟨nm, .bytesCalldata, false⟩
    let rt0 := (entryRuntime ctx cs [b.defaultBinding]).pushScope
    have hlu : rt0.lookupLocal? nm = some (Value.bytes []) := by
      simp [rt0, b, BindingDecl.defaultBinding, Ty.defaultValue, entryRuntime,
        Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
    have hco : Ty.bytesCalldata.coerceValue? (Value.bytes []) = some (Value.bytes []) := rfl
    let rt1 := (rt0.allocMemory (Value.bytes [])).1
    let ref := (rt0.allocMemory (Value.bytes [])).2
    have hass : rt1.assignLocalRaw? nm ref = some { rt1 with locals := [[], [(nm, ref)]] } := by
      simp [rt1, rt0, b, BindingDecl.defaultBinding, Ty.defaultValue, entryRuntime,
        Runtime.pushScope, Runtime.allocMemory, Runtime.assignLocalRaw?, LocalEnv.assign?, Frame.assign?]
    refine ⟨{ rt1 with locals := [[], [(nm, ref)]] }, ?_, rfl⟩
    change rt0.localizeMemoryLocal .bytesCalldata nm = _
    rw [Runtime.localizeMemoryLocal, hlu]; dsimp only
    rw [hco]; change rt1.assignLocalRaw? nm ref = _; exact hass

private theorem stmtEvals_constByteArray {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {rname : String} {cs : CStmt} {bs : List Nat}
    (hloc : ∃ rt' : Runtime, rt.pushScope.localizeMemoryLocal .bytesCalldata rname = some rt' ∧
      rt'.state = rt.state)
    (hb : constByteArrayBody? rname cs = some bs) :
    ∃ rt' : Runtime, StmtEvals table ctx rt cs (.returned rt' [Value.bytes (bs.map normByte)]) ∧
      rt'.state = rt.state := by
  have hret : ∀ r : Runtime, StmtEvals table ctx r (.returnValues [.byteArray bs])
      (.returned r [Value.bytes (bs.map normByte)]) := fun r =>
    stmtEvals_returnValues (exprReturnListEvals_cons (by intro _ h; cases h) (by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel]) (exprReturnListEvals_nil _ _))
  unfold constByteArrayBody? at hb; split at hb
  · cases hb; exact ⟨rt, hret rt, rfl⟩
  · cases hb
    obtain ⟨n, hn⟩ := hret rt.pushScope
    have hpop : rt.pushScope.popScope = rt := by cases rt; rfl
    exact ⟨rt, ⟨n + 1, by
      rw [Stmt.eval]; simp [Stmt.evalList, hn, Result.mapRuntime, hpop, solidcore_simps]⟩, rfl⟩
  · rename_i nm _
    split at hb
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hb
      obtain ⟨rt1, hrt1, hst1⟩ := hloc
      obtain ⟨n, hn⟩ := hret rt1.pushScope
      have hpop1 : rt1.pushScope.popScope = rt1 := by cases rt1; rfl
      refine ⟨rt1.popScope, ⟨n + 2, ?_⟩, by cases rt1; simpa [Runtime.popScope] using hst1⟩
      rw [Stmt.eval]; simp only [Stmt.evalList, Stmt.eval, hrt1, hn, Result.mapRuntime, hpop1, solidcore_simps]
    · cases hb
  · cases hb

private theorem isBytesCalldataRet_eq {bs : List BindingDecl} (h : isBytesCalldataRet bs = true) :
    ∃ r, bs = [r] ∧ r.isStorageRef = false ∧ r.ty = .bytesCalldata := by
  cases bs with
  | nil => simp [isBytesCalldataRet] at h
  | cons b tl =>
    cases tl with
    | cons _ _ => simp [isBytesCalldataRet] at h
    | nil =>
      cases b with | mk n ty sr =>
        simp only [isBytesCalldataRet, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨⟨n, ty, sr⟩, rfl, h.1, by cases ty <;> simp_all⟩

private theorem call_constByteArray {table : FunctionTable} {ctx : Context} {cs : State}
    {cfn : FunctionDef} {bs : List Nat} (hp : cfn.params = [])
    (hacc : cfn.acceptsValue ctx.value = true) (hret : isBytesCalldataRet cfn.returns = true)
    (hb : constByteArrayBody? ((cfn.returns.head?.map (·.name)).getD "") cfn.body = some bs) :
    ∃ n cs', cs'.storage = cs.storage ∧ cs'.events = cs.events ∧ ∀ m, n ≤ m →
      cfn.call? m table ctx cs [] = some (.returned cs' [Value.bytes (bs.map normByte)]) := by
  obtain ⟨r, hr, hsr, hty⟩ := isBytesCalldataRet_eq hret
  have hfr : cfn.initialFrame? [] = some cfn.returnDefaultBindings := by
    simp [FunctionDef.initialFrame?, hp, BindingDecl.bindArgs?]
  have hloc : ∃ rt' : Runtime, (entryRuntime ctx cs cfn.returnDefaultBindings).pushScope.localizeMemoryLocal
      .bytesCalldata r.name = some rt' ∧ rt'.state = (entryRuntime ctx cs cfn.returnDefaultBindings).state := by
    simpa [FunctionDef.returnDefaultBindings, hr, entryRuntime] using
      localizeBytes_entry (ctx := ctx) (cs := cs) hsr hty
  have hb' : constByteArrayBody? r.name cfn.body = some bs := by simpa [hr] using hb
  obtain ⟨rt', hbody, hst'⟩ := stmtEvals_constByteArray (table := table) (ctx := ctx)
    (rt := entryRuntime ctx cs cfn.returnDefaultBindings) hloc hb'
  obtain ⟨n, hn⟩ := call?_of_bodyEvals hacc hfr hbody
  refine ⟨n, rt'.state, by rw [hst']; rfl, by rw [hst']; rfl, fun m hm => ?_⟩
  rw [hn m hm]
  simp [FunctionDef.callBodyResult, FunctionDef.coerceReturnValues, coerceReturnBindings,
    coerceReturnBindings.coerce, hr, hty, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, Ty.coerceValue?, Value.untagFixedBytes, solidcore_simps]

/-- **Soundness of `chkConstString`:** any constant string view accepted by the checker
    satisfies `DirectAgrees` on arbitrary storage and environment. -/
theorem constString_sound {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {evs : List EventDef} {P : Contract} {table : FunctionTable}
    {pv qv pref : String} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkConstString pv qv pref body cfn = true)
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {ctx : Context} {cs : State}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0) :
    DirectAgrees oracle fields errs evs body P table cfn world bindings bc imm ctx cs [] := by
  unfold chkConstString at hc
  split at hc; · cases hc
  rename_i bs hbs; dsimp only at hc; split at hc; · cases hc
  rename_i ws hws
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hpay⟩, hret⟩, hpre⟩, hpq⟩, hhi⟩, hlen256⟩, hwlen⟩, hwsLt⟩, hhd⟩, htl⟩, habi⟩ := hc
  have hbody : body = constStringModel pv qv pref bs.length ws := by
    have hsplit : body = body.take 6 ++ (body.drop 6).take ((bs.length + 31) / 32) ++
        body.drop (6 + (bs.length + 31) / 32) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    rw [hsplit, chkHead_eq hhd, unMstoreLitWords_eq hws, chkTail_eq htl, constStringModel, hwlen]
  obtain ⟨d', hex, hstop, hobs, hst, hev⟩ := exec_constStringModel (oracle := oracle) (fields := fields)
    (P := P) (table := table) (ctx := ctx) (d := initState errs world bindings bc imm)
    hpq hpre hwlen hlen256 (hwlen ▸ hhi) hwsLt
  have hacc : cfn.acceptsValue ctx.value = true := by
    simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  obtain ⟨n, cs', hcsS, hcsE, hcall⟩ := call_constByteArray (table := table) (ctx := ctx) (cs := cs) hp hacc hret hbs
  obtain ⟨r, hr, _, hty⟩ := isBytesCalldataRet_eq hret
  refine ⟨⟨true, (constStringWords bs.length ws).flatMap wordBytes, d'.world⟩, ?_, n, fun m hm => ?_⟩
  · rw [executeBody_eq, hbody, hex]; simp [finishFrame, hstop, hobs]
  · rw [hcall m hm]; dsimp only [ResultAgrees]
    exact ⟨rfl, by rw [hr]; simpa [hty] using habi,
      fun s hs => by rw [hst, StorageAgrees] at *; exact by rw [State.loadSlot, hcsS]; exact hS s hs,
      by rw [hev, hcsE]; exact logsAgree_nil _ _ _⟩

end VeritySolidCore.Direct.Bytes
