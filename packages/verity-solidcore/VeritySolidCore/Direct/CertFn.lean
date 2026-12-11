import VeritySolidCore.Direct.CertStmtSound

/-!
# Function certificates and `directCert_sound`

A `DFnCert` names the importer's entry prologue (if any), links each SolidCore parameter to the
model's parameter binding with a width, gives the return types and the body certificate, and
declares the assumptions it uses (mapping Keccak, custom errors). `chkFn` is the Bool checker,
decided by the kernel on the two literals; `directCert_sound` proves the direct statement.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.PhysicalMemory
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Bridge

/-- An immutable a certificate reads: SolidCore's field keeps the word, and the entry state
    holds the model's value, below `2 ^ bits`. Satisfied by building SolidCore's immutables
    from the model's (`immutables`). -/
def ImmAgrees (ctx : Context) (cs : State) (imm : String → Verity.Core.Uint256) (n : String)
    (bits : Nat) : Prop :=
  ∃ f, ctx.immutableField? n = some f ∧
    f.ty.coerceValue? (Value.word (imm n).val) = some (Value.word (imm n).val) ∧
    ImmutableMap.lookup? cs.immutables n = some (Value.word (imm n).val) ∧ (imm n).val < 2 ^ bits

/-- An empty assumption list discharges its obligation (kernel-checked emptiness). -/
theorem forall_mem_of_isEmpty {α : Type} {l : List α} {P : α → Prop} (h : l.isEmpty = true) :
    ∀ a ∈ l, P a := by
  cases l with
  | nil => exact nofun
  | cons _ _ => cases h

/-- A function certificate. -/
structure DFnCert where
  /-- `some gs`: the model body starts with the importer's entry prologue with guards `gs`
      (argument position, width) -/
  guards : Option (List (Nat × Nat)) := none
  /-- the prologue stores the free-memory pointer before the guards -/
  fmp : Bool := true
  /-- the model ends with `stop` (a void function whose body falls through) -/
  void : Bool := false
  /-- SolidCore parameter `i` ↔ model binding `params[i].m`, of width `params[i].bits` -/
  params : List LocalLink := []
  rets : List SolType := []
  assume : DAssume := {}
  body : StC
  deriving Repr

/-! ## Readers -/

def isGuard (i b : Nat) (s : MStmt) : Bool :=
  match MSV.ite? s with
  | some (c, [], [r]) =>
      match MV.lt? c with
      | some (cd, lim) =>
          match MV.cdload? cd with
          | some off => MSV.isRevertEmpty r && MV.lit? off == some (4 + 32 * i) &&
              MV.lit? lim == some (2 ^ b)
          | none => false
      | none => false
  | _ => false

theorem isGuard_eq {i b : Nat} {s : MStmt} (h : isGuard i b s = true) : s = entryGuard i b := by
  unfold isGuard at h
  split at h
  · rename_i c r hite
    split at h
    · rename_i cd lim hlt
      split at h
      · rename_i off hcd
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [MSV.ite?_eq hite, MSV.isRevertEmpty_eq h.1.1, MV.lt?_eq hlt, MV.cdload?_eq hcd,
          MV.lit?_eq h.1.2, MV.lit?_eq h.2]
        rfl
      · cases h
    · cases h
  · cases h

/-- Read the guards off the front of a model list; returns the rest. -/
def chkGuards : List (Nat × Nat) → List MStmt → Option (List MStmt)
  | [], ms => some ms
  | g :: gs, m :: ms => if isGuard g.1 g.2 m then chkGuards gs ms else none
  | _ :: _, [] => none

theorem chkGuards_eq : ∀ {gs : List (Nat × Nat)} {ms rest : List MStmt},
    chkGuards gs ms = some rest → ms = gs.map (fun g => entryGuard g.1 g.2) ++ rest
  | [], ms, rest, h => by simp only [chkGuards, Option.some.injEq] at h; subst h; rfl
  | g :: gs, m :: ms, rest, h => by
      simp only [chkGuards] at h
      split at h
      · rename_i hg
        rw [isGuard_eq hg, chkGuards_eq h]; rfl
      · cases h
  | _ :: _, [], _, h => by simp [chkGuards] at h

/-- The prologue's statements (`fmp`: with the free-memory-pointer store; the importer omits
    it when the function uses no memory). -/
def prologueOf : Option (List (Nat × Nat)) → Bool → List MStmt
  | none, _ => []
  | some gs, true => entryPrologue gs
  | some gs, false => gs.map (fun g => entryGuard g.1 g.2)

/-- Read the prologue off the front of a model body. -/
def chkPrologue : Option (List (Nat × Nat)) → Bool → List MStmt → Option (List MStmt)
  | none, _, ms => some ms
  | some gs, false, ms => chkGuards gs ms
  | some gs, true, m :: ms =>
      match MSV.mstore? m with
      | some (a, v) => if MV.lit? a == some 64 && MV.lit? v == some 128 then chkGuards gs ms
          else none
      | none => none
  | some _, true, [] => none

theorem chkPrologue_eq {g : Option (List (Nat × Nat))} {fmp : Bool} {ms rest : List MStmt}
    (h : chkPrologue g fmp ms = some rest) : ms = prologueOf g fmp ++ rest := by
  cases g with
  | none => simp only [chkPrologue, Option.some.injEq] at h; subst h; rfl
  | some gs =>
      cases fmp with
      | false => simp only [chkPrologue] at h; exact chkGuards_eq h
      | true =>
      cases ms with
      | nil => simp [chkPrologue] at h
      | cons m ms =>
          simp only [chkPrologue] at h
          split at h
          · rename_i a v hm
            split at h
            · rename_i hl
              simp only [Bool.and_eq_true, beq_iff_eq] at hl
              rw [MSV.mstore?_eq hm, MV.lit?_eq hl.1, MV.lit?_eq hl.2, chkGuards_eq h]
              rfl
            · cases h
          · cases h

/-- Supported entry return types, compared as SolidCore declares them. -/
def tyEqB : Ty → Ty → Bool
  | .uint256, .uint256 | .address, .address | .bool, .bool => true
  | .fixedBytes n, .fixedBytes m => n == m
  | _, _ => false

theorem tyEqB_eq {a b : Ty} (h : tyEqB a b = true) : a = b := by
  unfold tyEqB at h; split at h <;> simp_all

def retsOKB : List BindingDecl → List SolType → Bool
  | [], [] => true
  | b :: bs, ty :: tys => isRetTy ty && tyEqB b.ty (retCTy ty) && retsOKB bs tys
  | _, _ => false

theorem retsOKB_sound {cfn : FunctionDef} {tys : List SolType}
    (h : retsOKB cfn.returns tys = true) : RetsOK cfn tys (tys.map retSpec) := by
  refine ⟨?_, ?_, rfl⟩
  · revert h; generalize cfn.returns = bs
    induction tys generalizing bs with
    | nil => intro _ ty hty; cases hty
    | cons t ts ih =>
        intro h ty hty
        cases bs with
        | nil => simp [retsOKB] at h
        | cons b bs =>
            simp only [retsOKB, Bool.and_eq_true] at h
            rcases List.mem_cons.mp hty with rfl | hty
            · exact h.1.1
            · exact ih bs h.2 ty hty
  · revert h; generalize cfn.returns = bs
    induction tys generalizing bs with
    | nil => intro h; cases bs <;> simp_all [retsOKB]
    | cons t ts ih =>
        intro h
        cases bs with
        | nil => simp [retsOKB] at h
        | cons b bs =>
            simp only [retsOKB, Bool.and_eq_true] at h
            simp [tyEqB_eq h.1.2, ih bs h.2]

/-! ## Parameters -/

/-- SolidCore parameter `p` is linked by `l` (same name) and is a `uint256` / `address`. -/
def paramsOKB : List LocalLink → List BindingDecl → Bool
  | [], [] => true
  | l :: ls, p :: ps => p.name == l.c && !l.fb32 && (tyEqB p.ty .uint256 || tyEqB p.ty .address) &&
      decide (l.bits ≤ 256) && paramsOKB ls ps
  | _, _ => false

/-- The parameter part of SolidCore's entry frame for word arguments. -/
def bindFrame (ps : List BindingDecl) (ws : List Nat) : Frame :=
  (ps.zip ws).map fun pw => (pw.1.name, Value.word pw.2)

theorem coerce_word {ty : Ty} (h : (tyEqB ty .uint256 || tyEqB ty .address) = true) (w : Nat) :
    ty.coerceValue? (Value.word w) = some (Value.word w) := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h <;> rw [tyEqB_eq h] <;> rfl

theorem bindArgs_words {bindings : Env} :
    ∀ {ls : List LocalLink} {ps : List BindingDecl} {ws : List Nat}, paramsOKB ls ps = true →
      ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws →
      BindingDecl.bindArgs? ps (ws.map Value.word) = some (bindFrame ps ws)
  | [], [], [], _, _ => rfl
  | l :: ls, p :: ps, w :: ws, h, ⟨_, _, ha⟩ => by
      simp only [paramsOKB, Bool.and_eq_true] at h
      simp [BindingDecl.bindArgs?, BindingDecl.bindArg?, coerce_word h.1.1.2,
        bindArgs_words h.2 ha, bindFrame]
  | [], [], _ :: _, _, h => by simp [ArgsBound] at h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [paramsOKB] at h
  | _ :: _, _ :: _, [], _, h => by simp [ArgsBound] at h

theorem paramsOKB_mem : ∀ {ls : List LocalLink} {ps : List BindingDecl}, paramsOKB ls ps = true →
    ∀ l ∈ ls, ∃ p ∈ ps, p.name = l.c
  | [], _, _, l, hl => by cases hl
  | l :: ls, p :: ps, h, l', hl' => by
      simp only [paramsOKB, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact ⟨p, List.mem_cons_self .., h.1.1.1.1⟩
      · obtain ⟨q, hq, he⟩ := paramsOKB_mem h.2 l' hl'
        exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
  | _ :: _, [], h, _, _ => by simp [paramsOKB] at h

theorem lookup_bindFrame {bindings : Env} {rest : Frame} :
    ∀ {ls : List LocalLink} {ps : List BindingDecl} {ws : List Nat}, paramsOKB ls ps = true →
      ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws → (ps.map (·.name)).Nodup →
      ∀ l ∈ ls, Frame.lookup? (bindFrame ps ws ++ rest) l.c =
        some (l.val (lookupValue bindings l.m)) ∧ lookupValue bindings l.m < 2 ^ l.bits
  | [], _, _, _, _, _, l, hl => by cases hl
  | l :: ls, p :: ps, w :: ws, h, ⟨hv, hb, ha⟩, hn, l', hl' => by
      simp only [paramsOKB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hl' with rfl | hl'
      · simp [bindFrame, Frame.lookup?, LocalLink.val, h.1.1.1.1, h.1.1.1.2, hv, hb]
      · obtain ⟨h1, h2⟩ := lookup_bindFrame h.2 ha hn.2 l' hl'
        have hne : p.name ≠ l'.c := by
          intro he
          obtain ⟨q, hq, hqe⟩ := paramsOKB_mem h.2 l' hl'
          exact hn.1 (List.mem_map.mpr ⟨q, hq, hqe.trans he.symm⟩)
        simp only [bindFrame, List.zip_cons_cons, List.map_cons, List.cons_append, Frame.lookup?,
          hne, ↓reduceIte]
        exact ⟨h1, h2⟩
  | _ :: _, [], _, h, _, _, _, _ => by simp [paramsOKB] at h
  | _ :: _, _ :: _, [], _, h, _, _, _ => by simp [ArgsBound] at h

/-! ## Guards -/

/-- Each guard checks a linked parameter at least as wide as its width. -/
def guardsOKB : Option (List (Nat × Nat)) → List LocalLink → Bool
  | none, _ => true
  | some gs, ls => gs.all fun g => match ls[g.1]? with
      | some l => decide (l.bits ≤ g.2) && decide (g.2 < 256) && decide (4 + 32 * g.1 < 2 ^ 256)
      | none => false

theorem argsBound_get {bindings : Env} :
    ∀ {ls : List LocalLink} {ws : List Nat} {i : Nat} {l : LocalLink},
      ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws → ls[i]? = some l →
      ∃ w, ws[i]? = some w ∧ w < 2 ^ l.bits
  | [], _, _, _, _, h => by simp at h
  | l :: ls, w :: ws, 0, l', ⟨_, hb, _⟩, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨w, rfl, hb⟩
  | l :: ls, w :: ws, i + 1, l', ⟨_, _, ha⟩, h => by
      simpa using argsBound_get (i := i) ha (by simpa using h)
  | _ :: _, [], _, _, h, _ => by simp [ArgsBound] at h

theorem guardsPass_of {bindings : Env} {world : Verity.ContractState} {ls : List LocalLink}
    {ws : List Nat} {gs : List (Nat × Nat)} (hg : guardsOKB (some gs) ls = true)
    (hA : ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws) (hC : CalldataWords world ws) :
    GuardsPass world.calldata gs := by
  intro g hgm
  simp only [guardsOKB, List.all_eq_true] at hg
  have h1 := hg g hgm
  split at h1
  · rename_i l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb⟩ := argsBound_get hA hl
    obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.mp hw
    refine ⟨h1.1.2, h1.2, w, ?_, Nat.lt_of_lt_of_le hwb (Nat.pow_le_pow_right (by decide) h1.1.1)⟩
    rw [hC g.1 hlt, hi]
  · cases h1

/-! ## The function checker -/

/-- **The direct function checker.** -/
def chkFn (st : DStatic) (c : DFnCert) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body with
  | none => false
  | some rest =>
      let ms := if c.void then rest.dropLast else rest
      (!c.void || rest.getLast?.map MSV.isStop == some true) &&
      ((chkStmt { st with checked := true } c.assume
        { locals := c.params, fmp := if c.guards.isSome && c.fmp then some 128 else none,
          smallArr := c.assume.smallArraySlots }
        (.entry (c.rets.map retSpec)) c.body ms
        cfn.body).map fun o => (o.ft, o.rv)) == some (c.void, false) &&
      retsOKB cfn.returns c.rets && (!c.void || cfn.returns.isEmpty) &&
      paramsOKB c.params cfn.params && decide ((cfn.params.map (·.name)).Nodup) &&
      !cfn.payable && guardsOKB c.guards c.params

/-- The model's body, split by a certificate. -/
theorem body_split {c : DFnCert} {body rest : List MStmt}
    (hp : chkPrologue c.guards c.fmp body = some rest)
    (hv : (!c.void || rest.getLast?.map MSV.isStop == some true) = true) :
    body = prologueOf c.guards c.fmp ++ ((if c.void then rest.dropLast else rest) ++
      (if c.void then [.stop] else [])) := by
  rw [chkPrologue_eq hp]
  congr 1
  cases hc : c.void
  · simp
  · simp only [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at hv
    obtain ⟨m, hm, hs⟩ := Option.map_eq_some_iff.mp hv
    simp only [↓reduceIte]
    rw [split_last hm, MSV.isStop_eq hs]
    simp

/-! ## Soundness -/

theorem prologue_exec {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {g : Option (List (Nat × Nat))} {fmp : Bool}
    (hg : ∀ gs, g = some gs → GuardsPass world.calldata gs) :
    ∃ d1, execStmtList oracle fields (initState errs world bindings bc imm) (prologueOf g fmp) =
      .continue d1 ∧ d1.world.storageWords = (beginTransaction world).storageWords ∧
      d1.bindings = bindings ∧ d1.errors = errs ∧ d1.world.sender = world.sender ∧
      d1.world.thisAddress = world.thisAddress ∧ d1.immutable = imm ∧ d1.world.events = [] ∧
      d1.world.blockTimestamp = world.blockTimestamp ∧
      ((g.isSome && fmp) = true → (d1.world.memory 64).val = 128 ∧ Coherent d1.world) := by
  cases g with
  | none =>
      exact ⟨_, execStmtList_nil _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  | some gs =>
      cases fmp with
      | true =>
          refine ⟨_, exec_entryPrologue (hg gs rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
          refine ⟨?_, PhysicalMemory.writePhysicalMemoryWord_coherent _ _ _⟩
          rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt (by decide)
      | false =>
          exact ⟨_, execGuards (hg gs rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩

theorem initial_sRel {X : DCtx} {ls : List LocalLink} {d : DenoteState} {cs : State}
    {world : Verity.ContractState} {frame : Frame} {fmp : Option Nat} {sa : List Nat}
    (hw : d.world.storageWords = (beginTransaction world).storageWords)
    (hS : StorageAgrees world cs) (herr : d.errors = X.errs)
    (hloc : ∀ l ∈ ls, Frame.lookup? frame l.c = some (l.val (lookupValue d.bindings l.m)) ∧
      lookupValue d.bindings l.m < 2 ^ l.bits)
    (hctx : X.ctx.sender = d.world.sender.val ∧ X.ctx.self = d.world.thisAddress.val ∧
      (X.usesTime = true → X.ctx.blockEnv.timestamp = d.world.blockTimestamp.val))
    (himm : cs.immutables = X.imm0 ∧ ∀ ib ∈ X.imms, ImmOK X d ib.1 ib.2)
    (hev : d.world.events = []) (hev0 : X.ev0 = cs.events)
    (hfmp : ∀ fp, fmp = some fp → (d.world.memory 64).val = fp ∧ Coherent d.world := by intro _ h; cases h)
    (hcb : X.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hsa : ∀ s ∈ sa, SmallArraySlot world s := by intro _ h; cases h) :
    SRel X { locals := ls, fmp := fmp, smallArr := sa } d d (entryRuntime X.ctx cs frame) := by
  refine ⟨fun s hs => ?_, fun l hl => ?_, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), EnvFixed.refl d, hctx, herr, by simp [entryRuntime],
    (fun _ h => by cases h), (fun _ h => by cases h), himm, ?_, hfmp,
    fun hc s hs => by rw [hw]; exact hcb hc s hs,
    fun s hs => by obtain ⟨h1, h2, h3⟩ := hsa s hs; exact ⟨by rw [hw]; exact h1, h2, h3⟩⟩
  · rw [entryRuntime_loadSlot, hw]; exact hS s hs
  · obtain ⟨h1, h2⟩ := hloc l hl
    exact ⟨by simp [entryRuntime, Runtime.lookupLocal?, LocalEnv.lookup?, h1], h2⟩
  · unfold LogsRel; rw [hev, hev0]; exact logsAgree_nil _ _ _

/-- **Soundness of the direct checker, request-free form**: the certified SolidCore call tree
    has no request node and its leaf agrees with the model. -/
theorem directCert_soundT {st : DStatic} {c : DFnCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFn st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors,
      ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events,
      EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro _ h; cases h) :
    DirectAgreesT oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm
      ctx cs (ws.map Value.word) := by
  let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms,
    st.evs, cs.events, c.assume.usesTime, c.assume.cleanBoolSlots⟩
  have hX : Conforms X { st with checked := true } c.assume :=
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub,
      fun h => h, hWK, rfl, hAK⟩
  unfold chkFn at hc; split at hc; · cases hc
  rename_i rest hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, hchk⟩, hret⟩, hvoid⟩, hpar⟩, hnd⟩, hpay⟩, hgd⟩ := hc
  obtain ⟨d1, hpro, hw, hb, herr, hsnd, hthis, himm, hev, hts, hfmp⟩ :=
    prologue_exec (oracle := oracle) (fields := st.fields) (errs := st.errs) (bindings := bindings)
      (bc := bc) (imm := imm) (g := c.guards) (fmp := c.fmp) (fun gs h => guardsPass_of (h ▸ hgd) hArgs hCd)
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by
    simp [FunctionDef.initialFrame?, bindArgs_words hpar hArgs]
  have hR := initial_sRel (X := X) (ls := c.params)
    (fmp := if c.guards.isSome && c.fmp then some 128 else none) (sa := c.assume.smallArraySlots)
    hw hS herr (fun l hl => by rw [hb]; exact lookup_bindFrame (rest := cfn.returnDefaultBindings) hpar hArgs hnd l hl)
    ⟨by rw [hsnd]; exact hEnv.sender, by rw [hthis]; exact hEnv.self, fun ht => by rw [hts]; exact hT ht⟩
    ⟨rfl, fun ib hib => by unfold ImmOK; rw [himm]; exact hImm ib hib⟩ hev rfl
    (fun fp hfp => by split at hfp <;> simp_all [hfmp]) hCB hSA
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hend : EndOK c.void cfn (if c.void then [.stop] else []) c.rets (c.rets.map retSpec) :=
    ⟨retsOKB_sound hret, fun h => ⟨by simp [h], by simpa [h] using hvoid⟩, fun h => by simp [h]⟩
  rw [body_split hp hv]; obtain ⟨o, ho, hoo⟩ := Option.map_eq_some_iff.mp hchk
  simp only [Prod.mk.injEq] at hoo; have hB := chkStmt_sound hX c.body ho; rw [hoo.1, hoo.2] at hB
  exact directAgreesT_of_entry hpro (by simpa only [Bool.and_eq_true] using hR) hAcc hFrame hB hend hS rfl

/-- **Soundness of the direct checker.** An accepted function certificate proves the direct
    statement, for every caller, storage and argument words satisfying the hypotheses. -/
theorem directCert_sound {st : DStatic} {c : DFnCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFn st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors,
      ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events,
      EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro _ h; cases h) :
    DirectAgrees oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx
      cs (ws.map Value.word) :=
  (directCert_soundT hc hS hEnv hV0 hL hArgs hCd hK hE hErr hImm hEv hSub hT hWK hCB hAK hSA).direct

/-- **Soundness under every SolidCore environment**: a certified function makes no external
    request, so its agreement holds whatever the environment answers. -/
theorem directCert_sound_env {st : DStatic} {c : DFnCert} {body : List MStmt}
    {cfn : FunctionDef}
    (hc : chkFn st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors,
      ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events,
      EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro _ h; cases h) :
    DirectAgreesEnv oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm
      ctx cs (ws.map Value.word) :=
  (directCert_soundT hc hS hEnv hV0 hL hArgs hCd hK hE hErr hImm hEv hSub hT hWK hCB hAK hSA).env

end VeritySolidCore.Direct
