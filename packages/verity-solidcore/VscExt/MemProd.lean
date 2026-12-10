-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.MemFrameSound

/-!
# Flat memory structs: L4, L5 (no-escape), and L6 (fresh producer return) (`VscExt.MemProd`)

Provides memory-struct producer/consumer soundness (L4, L5, L6):
* Flat value-field struct types (`valueTy`, `wordFieldTy`, `flatTy`, `wordFlatTy`, `memRefTy`) and
  their SolidCore default/coercion/allocation/localization lemmas;
* **L4 (`l4_field_kept`, `l4_fields_kept`)**: model slices not assigning a link's scalar field
  locals preserve their values;
* **L5 (`memParamsOK`, `l5_consumer`, `l5_consumer_capture`)**: read-only flat-struct parameter
  discipline (rejecting nested structs, arrays, `bytes`, `string`, writes through parameters, and
  whole-value uses such as returning a parameter) plus semantic no-escape for void consumers;
* **L6 (`MemFrameX`, `KeptX`, `prodS`, `producerOK`, `producer_fresh_sound`)**: a producer callee
  with one flat-struct return `r` localized in the callee body and written only in place through
  `r.i = e` preserves every pre-call memory object (`MemFrame`) and returns a fresh `memoryRef id`
  with `rtIn.nextMemory ≤ id < rtOut.nextMemory` (distinct from every pre-call object).
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

/-! ## Flat value-field struct types -/

/-- A scalar value type (one word, no memory reference). -/
def valueTy : Ty → Bool
  | .bool | .address | .uint256 | .int256 | .fixedBytes _ | .enumStorage _ => true
  | _ => false

/-- A word-represented value field type (default value `Value.word 0`, coerces cleanly). -/
def wordFieldTy : Ty → Bool
  | .bool | .address | .uint256 => true
  | _ => false

/-- A flat memory struct: a non-empty tuple of value types (no nested structs, arrays, or bytes). -/
def flatTy : Ty → Bool
  | .tuple ts => !ts.isEmpty && ts.all valueTy
  | _ => false

/-- A flat word-field memory struct: a non-empty tuple of word-represented value types. -/
def wordFlatTy : Ty → Bool
  | .tuple ts => !ts.isEmpty && ts.all wordFieldTy
  | _ => false

/-- Number of fields of a tuple type (0 for non-tuples). -/
def tupleArity : Ty → Nat
  | .tuple ts => ts.length
  | _ => 0

/-- Any reference type held in memory (structs, arrays, bytes). -/
def memRefTy : Ty → Bool
  | .tuple _ | .fixedArray _ _ | .dynamicArray _ | .bytesCalldata => true
  | _ => false

theorem wordFieldTy_valueTy {t : Ty} (h : wordFieldTy t = true) : valueTy t = true := by
  cases t <;> simp [wordFieldTy, valueTy] at h ⊢

theorem wordFlatTy_flatTy {ty : Ty} (h : wordFlatTy ty = true) : flatTy ty = true := by
  cases ty with
  | tuple ts =>
      simp only [wordFlatTy, flatTy, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun t ht => wordFieldTy_valueTy (h.2 t ht)⟩
  | _ => simp [wordFlatTy] at h

theorem wordFieldTy_default {t : Ty} (h : wordFieldTy t = true) : t.defaultValue = .word 0 := by
  cases t <;> simp [wordFieldTy, Ty.defaultValue] at h ⊢

theorem wordFieldTy_coerce_zero {t : Ty} (h : wordFieldTy t = true) :
    t.coerceValue? (.word 0) = some (.word 0) := by
  cases t <;> simp [wordFieldTy, Ty.coerceValue?, wordEq, SolidCore.Solidity.Shared.norm] at h ⊢

theorem wordFlatTy_default_eq {ts : List Ty} (h : ts.all wordFieldTy = true) :
    ts.map Ty.defaultValue = List.replicate ts.length (Value.word 0) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [wordFieldTy_default h.1, ih h.2, List.replicate_succ]

theorem wordFlatTy_coerce_zeros : ∀ {ts : List Ty}, ts.all wordFieldTy = true →
    Ty.coerceTupleValues? ts (List.replicate ts.length (Value.word 0)) =
      some (List.replicate ts.length (Value.word 0))
  | [], _ => rfl
  | t :: ts, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [Ty.coerceTupleValues?, List.replicate_succ, wordFieldTy_coerce_zero h.1, wordFlatTy_coerce_zeros h.2]

theorem wordFlatTy_coerce_default {ts ts' : List Ty} (h : ts.all wordFieldTy = true)
    (h' : ts'.all wordFieldTy = true) (hlen : ts'.length = ts.length) :
    (Ty.tuple ts').coerceValue? (Ty.tuple ts).defaultValue =
      some (.tuple (List.replicate ts.length (Value.word 0))) := by
  simp only [Ty.defaultValue, Ty.coerceValue?, wordFlatTy_default_eq h, ← hlen, wordFlatTy_coerce_zeros h']

theorem storedValues_words (rt : Runtime) :
    ∀ (ws : List Nat), rt.memoryStoredValues (ws.map Value.word) = (rt, ws.map Value.word)
  | [] => rfl
  | w :: ws => by
      unfold Runtime.memoryStoredValues
      simp only [List.map_cons, Value.isMemoryObject, Bool.false_eq_true, ↓reduceIte]
      rw [storedValues_words rt ws]

theorem storedValue_tuple_words (rt : Runtime) (ws : List Nat) :
    rt.memoryStoredValue (.tuple (ws.map Value.word)) = (rt, .tuple (ws.map Value.word)) := by
  unfold Runtime.memoryStoredValue; rw [storedValues_words]

theorem replicate_word_map (n : Nat) :
    List.replicate n (Value.word 0) = (List.replicate n 0).map Value.word :=
  (List.map_replicate).symm

theorem storedValue_tuple_zeros (rt : Runtime) (n : Nat) :
    rt.memoryStoredValue (.tuple (List.replicate n (Value.word 0))) =
      (rt, .tuple (List.replicate n (Value.word 0))) := by
  rw [replicate_word_map]; exact storedValue_tuple_words rt (List.replicate n 0)

theorem lookup_declare_self_val (L : LocalEnv) (y : String) (v : Value) :
    LocalEnv.lookup? (LocalEnv.declare L y v) y = some v := by
  cases L <;> simp [LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]

/-- `declareMemoryLocal` on a word-flat struct with its default value allocates fresh `rt.nextMemory`. -/
theorem declareMemoryLocal_wordFlat {rt : Runtime} {ts : List Ty} {x : String}
    (h : wordFlatTy (.tuple ts) = true) :
    ∃ rt', rt.declareMemoryLocal (.tuple ts) x (Ty.tuple ts).defaultValue = some rt' ∧
      rt' = (rt.allocMemory (.tuple (List.replicate ts.length (.word 0)))).1.declareLocal x (.memoryRef rt.nextMemory) := by
  simp only [wordFlatTy, Bool.and_eq_true] at h
  refine ⟨_, ?_, rfl⟩
  unfold Runtime.declareMemoryLocal
  rw [wordFlatTy_coerce_default h.2 h.2 rfl]
  simp only [bind, Option.bind, storedValue_tuple_zeros]; rfl

/-- `localizeMemoryLocal` on an already-referenced local is a no-op. -/
theorem localizeMemoryLocal_memRef {rt : Runtime} {ty : Ty} {x : String} {id : Nat}
    (hx : rt.lookupLocal? x = some (.memoryRef id)) :
    rt.localizeMemoryLocal ty x = some rt := by
  simp [Runtime.localizeMemoryLocal, hx]

private theorem lookup_popScope_of_frame0_none {L : LocalEnv} {x : String} (h0 : frameAt L 0 x = none) :
    LocalEnv.lookup? (L.drop 1) x = LocalEnv.lookup? L x := by
  cases L with
  | nil => rfl
  | cons f rest => simp only [frameAt, List.getElem?_cons_zero, Option.bind_some] at h0; simp [LocalEnv.lookup?, h0]

private theorem frame_assign_none_of_lookup_none {f : Frame} {y : String} {v : Value}
    (h : Frame.lookup? f y = none) : Frame.assign? f y v = none := by
  induction f with
  | nil => rfl
  | cons p rest ih =>
      simp only [Frame.lookup?] at h; split at h
      · cases h
      · rename_i hne; simp [Frame.assign?, hne, ih h]

private theorem assign?_frame0_none {L L' : LocalEnv} {y : String} {v : Value}
    (h0 : frameAt L 0 y = none) (ha : LocalEnv.assign? L y v = some L') : frameAt L' 0 y = none := by
  cases L with
  | nil => simp [LocalEnv.assign?] at ha
  | cons f rest =>
      simp only [frameAt, List.getElem?_cons_zero, Option.bind_some] at h0
      simp only [LocalEnv.assign?, frame_assign_none_of_lookup_none h0] at ha
      split at ha <;> cases ha
      simpa [frameAt] using h0

private theorem lookup_frame_assign?_self {f f' : Frame} {y : String} {v : Value}
    (h : Frame.assign? f y v = some f') : Frame.lookup? f' y = some v := by
  induction f generalizing f' with
  | nil => simp [Frame.assign?] at h
  | cons _ _ ih =>
      simp only [Frame.assign?] at h; split at h
      · rename_i heq; cases h; subst heq; simp [Frame.lookup?]
      · rename_i hne; split at h <;> cases h; rename_i u hu; simp [Frame.lookup?, hne, ih hu]

private theorem lookup_frame_none {f : Frame} {y : String} {v : Value} (h : Frame.assign? f y v = none) :
    Frame.lookup? f y = none := by
  induction f with
  | nil => rfl
  | cons _ _ ih =>
      simp only [Frame.assign?] at h; split at h
      · cases h
      · rename_i hne; split at h
        · cases h
        · rename_i hnone; simp [Frame.lookup?, hne, ih hnone]

private theorem lookup_assign?_self {L L' : LocalEnv} {y : String} {v : Value}
    (h : LocalEnv.assign? L y v = some L') : LocalEnv.lookup? L' y = some v := by
  induction L generalizing L' with
  | nil => simp [LocalEnv.assign?] at h
  | cons f _ ih =>
      simp only [LocalEnv.assign?] at h
      cases hf : Frame.assign? f y v with
      | some f' => simp only [hf] at h; cases h; simp [LocalEnv.lookup?, lookup_frame_assign?_self hf]
      | none =>
          simp only [hf] at h; split at h <;> cases h
          rename_i u hu; simp [LocalEnv.lookup?, lookup_frame_none hf, ih hu]

/-- `localizeMemoryLocal` on a default-initialized flat struct return allocates fresh `rt.nextMemory`. -/
theorem localizeMemoryLocal_fresh {rt rt' : Runtime} {ts ts' : List Ty} {r : String}
    (h : wordFlatTy (.tuple ts) = true) (h' : wordFlatTy (.tuple ts') = true) (hlen : ts'.length = ts.length)
    (hr : rt.lookupLocal? r = some (Ty.tuple ts).defaultValue)
    (hloc : rt.localizeMemoryLocal (.tuple ts') r = some rt') :
    rt'.nextMemory = rt.nextMemory + 1 ∧
    MemFrame rt rt' ∧
    rt'.lookupLocal? r = some (.memoryRef rt.nextMemory) ∧
    rt'.loadMemory? rt.nextMemory = some (.tuple (List.replicate ts.length (.word 0))) ∧
    rt'.locals.length = rt.locals.length ∧
    (frameAt rt.locals 0 r = none → frameAt rt'.locals 0 r = none) := by
  simp only [wordFlatTy, Bool.and_eq_true] at h h'
  unfold Runtime.localizeMemoryLocal at hloc
  rw [hr] at hloc
  have hdef : (Ty.tuple ts).defaultValue = .tuple (ts.map Ty.defaultValue) := by simp [Ty.defaultValue]
  rw [hdef] at hloc; dsimp only at hloc
  have hco : (Ty.tuple ts').coerceValue? (.tuple (ts.map Ty.defaultValue)) =
      some (.tuple (List.replicate ts.length (.word 0))) := by
    simpa [Ty.defaultValue] using wordFlatTy_coerce_default h.2 h'.2 hlen
  rw [hco] at hloc; simp only [bind, Option.bind, storedValue_tuple_zeros] at hloc
  have hmf : MemFrame rt rt' := (MemFrame.alloc rt _).trans (MemFrame.assignRaw hloc)
  unfold Runtime.assignLocalRaw? at hloc; split at hloc <;> cases hloc
  rename_i L' hL'
  refine ⟨by simp [Runtime.allocMemory], hmf, lookup_assign?_self hL', ?_, ?_, fun h0 => assign?_frame0_none h0 hL'⟩
  · simpa [Runtime.loadMemory?] using loadMemory?_allocMemory_same rt (.tuple (List.replicate ts.length (.word 0)))
  · simpa [Runtime.allocMemory] using assign?_length hL'

/-! ## L4: unwritten model scalar field bindings are preserved -/

/-- **L4.** A model slice that does not assign `c` (`asgL`) keeps `lookupValue d.bindings c`. -/
theorem l4_field_kept {oracle : DenoteOracle} {fields : List Field} {d d' : DenoteState}
    {ms : List VeritySolidCore.Direct.MStmt} {c : String} (hx : execStmtList oracle fields d ms = .continue d')
    (hc : (asgL ms).contains c = false) : lookupValue d'.bindings c = lookupValue d.bindings c :=
  execStmtList_preserves_unwritten_binding (by rw [← asgL_eq]; exact not_mem_of_contains_false hc) hx

/-- **L4** for all field scalar locals of a memory-struct link. -/
theorem l4_fields_kept {oracle : DenoteOracle} {fields : List Field} {d d' : DenoteState}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : List String}
    (hx : execStmtList oracle fields d ms = .continue d')
    (hc : cs.all (fun c => !(asgL ms).contains c) = true) :
    cs.map (lookupValue d'.bindings ·) = cs.map (lookupValue d.bindings ·) := by
  apply List.map_congr_left
  intro c hcm; have := List.all_eq_true.mp hc c hcm
  exact l4_field_kept hx (by simpa using this)

/-! ## L5: read-only flat-struct parameter discipline and consumer no-escape -/

mutual
/-- `p` appears only as a field read `index (var p) (word _)`, never as a whole value. -/
def readsOnlyE (p : String) : CExpr → Bool
  | .var x => x != p
  | .index (.var _) (.word _) => true
  | .index a b => readsOnlyE p a && readsOnlyE p b
  | .unary _ a => readsOnlyE p a
  | .castOp _ _ a => readsOnlyE p a
  | .binary _ a b => readsOnlyE p a && readsOnlyE p b
  | .ternary c t e => readsOnlyE p c && readsOnlyE p t && readsOnlyE p e
  | .encode _ none _ _ args => readsOnlyEs p args
  | .encode _ (some s) _ _ args => readsOnlyE p s && readsOnlyEs p args
  | .word _ | .storageRead .ref _ [] | .storageRead .header _ [] | .env _ | .self | .caller => true
  | _ => false

def readsOnlyEs (p : String) : List CExpr → Bool
  | [] => true
  | e :: es => readsOnlyE p e && readsOnlyEs p es
end

/-- `p` is never written through, rebound, returned, or passed whole to a callee (default-deny). -/
def readsOnlyS (p : String) : Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .skip => true
  | _ + 1, .varDecl _ x none => x != p
  | _ + 1, .varDecl _ x (some e) => x != p && readsOnlyE p e
  | _ + 1, .memoryVarDecl _ x none => x != p
  | _ + 1, .memoryVarDecl _ x (some e) => x != p && readsOnlyE p e
  | _ + 1, .memoryLocalize ty x => x != p || flatTy ty
  | _ + 1, .assign (.var x) e => x != p && readsOnlyE p e
  | _ + 1, .assign (.storage _) e => readsOnlyE p e
  | _ + 1, .assign (.index (.var x) (.word _)) e => x != p && readsOnlyE p e
  | _ + 1, .requireCustom c _ es => readsOnlyE p c && es.all (readsOnlyE p)
  | _ + 1, .revert _ es => es.all (readsOnlyE p)
  | _ + 1, .emitEvent _ es => es.all (readsOnlyE p)
  | _ + 1, .returnValues es => es.all (readsOnlyE p)
  | _ + 1, .storageAlias x _ => x != p
  | _ + 1, .storageAliasFrom x _ => x != p
  | _ + 1, .storageAliasAssignFrom x _ => x != p
  | _ + 1, .storageAliasAssignSlot x _ _ => x != p
  | _ + 1, .storageAliasPath x _ is => x != p && is.all (readsOnlyE p)
  | _ + 1, .storageAliasFromPath x _ is => x != p && is.all (readsOnlyE p)
  | _ + 1, .storageAliasAssignFromPath x _ is => x != p && is.all (readsOnlyE p)
  | _ + 1, .internalCall outs _ args => !outs.contains p && args.all (readsOnlyE p)
  | k + 1, .ifElse c t e => readsOnlyE p c && readsOnlyS p k t && readsOnlyS p k e
  | k + 1, .block ss => ss.all (readsOnlyS p k)
  | k + 1, .unchecked b => readsOnlyS p k b
  | k + 1, .captureReturn outs b => !outs.contains p && readsOnlyS p k b
  | k + 1, .tryExternalCall _ t cd v none _ _ _ _ b cl =>
      readsOnlyE p t && readsOnlyE p cd && readsOnlyE p v && cl.isEmpty && readsOnlyS p k b
  | _ + 1, _ => false

/-- **Callee parameter discipline**: every memory-reference parameter of `G` is a
    FLAT struct and is used read-only (never written, returned, aliased, or passed whole).
    Nested structs, memory arrays, `bytes`, and `string` parameters are all rejected. -/
def memParamsOK (G : InternalFunction) : Bool :=
  (G.params.filter (fun b => memRefTy b.ty)).all fun b => wordFlatTy b.ty && readsOnlyS b.name 24 G.body

/-- Every local binding in every frame is kept. -/
def AllKept (rt rt' : Runtime) : Prop := ∀ x, KeepsX x rt.locals rt'.locals

/-- **L5 (consumer no-escape):** a void callee whose body passes `frameS table [] [] k` leaves
    every pre-call memory object unchanged (`MemFrame`) and every caller local unchanged (`AllKept`). -/
theorem l5_consumer {table : FunctionTable} {ctx : Context} {ans : Answerer} {k : Nat}
    {fn : String} {args : List CExpr} {G : InternalFunction} {rt rt' : Runtime}
    (hargs : args.all noStateMutExprE = true) (hlu : table.lookup? fn = some G)
    (hb : frameS table [] [] k G.body = true) (hL : rt.locals ≠ [])
    (h : StmtEvalsA ans table ctx rt (.internalCall [] fn args) (.normal rt')) :
    MemFrame rt rt' ∧ AllKept rt rt' := by
  have hm : ∀ x, frameS table [x] [] (k + 1) (.internalCall [] fn args) = true := fun _ => by
    simp [frameS, outsOK, hargs, hlu, hb]
  exact ⟨(frameS_kept (hm "") hL h).1, fun x => (frameS_kept (hm x) hL h).2.2 x (List.mem_singleton_self x)⟩

/-- **L5** for `captureReturn [] (internalCall [] …)`. -/
theorem l5_consumer_capture {table : FunctionTable} {ctx : Context} {ans : Answerer} {k : Nat}
    {fn : String} {args : List CExpr} {G : InternalFunction} {rt rt' : Runtime}
    (hargs : args.all noStateMutExprE = true) (hlu : table.lookup? fn = some G)
    (hb : frameS table [] [] k G.body = true) (hL : rt.locals ≠ [])
    (h : StmtEvalsA ans table ctx rt (.captureReturn [] (.internalCall [] fn args)) (.normal rt')) :
    MemFrame rt rt' ∧ AllKept rt rt' := by
  have hm : ∀ x, frameS table [x] [] (k + 2) (.captureReturn [] (.internalCall [] fn args)) = true :=
    fun _ => by simp [frameS, outsOK, hargs, hlu, hb]
  exact ⟨(frameS_kept (hm "") hL h).1, fun x => (frameS_kept (hm x) hL h).2.2 x (List.mem_singleton_self x)⟩

/-! ## L6: producer with one writable freshly-localized object -/

/-- Every existing memory object EXCEPT `id` is kept; `nextMemory` only grows. -/
def MemFrameX (id : Nat) (rt rt' : Runtime) : Prop :=
  rt.nextMemory ≤ rt'.nextMemory ∧ ∀ j, j < rt.nextMemory → j ≠ id → rt'.loadMemory? j = rt.loadMemory? j

theorem MemFrame.toX {rt rt' : Runtime} (id : Nat) (h : MemFrame rt rt') : MemFrameX id rt rt' :=
  ⟨h.1, fun j hj _ => h.2 j hj⟩

theorem MemFrameX.trans {id : Nat} {a b c : Runtime} (h1 : MemFrameX id a b) (h2 : MemFrameX id b c) :
    MemFrameX id a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj hne => (h2.2 j (Nat.lt_of_lt_of_le hj h1.1) hne).trans (h1.2 j hj hne)⟩

/-- If `id` was freshly allocated (`a.nextMemory ≤ id`), then `MemFrame a b` followed by
    `MemFrameX id b c` preserves ALL pre-allocation objects of `a` (`MemFrame a c`). -/
theorem MemFrame.trans_freshX {id : Nat} {a b c : Runtime} (hid : a.nextMemory ≤ id)
    (h1 : MemFrame a b) (h2 : MemFrameX id b c) : MemFrame a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj =>
    (h2.2 j (Nat.lt_of_lt_of_le hj h1.1) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hid))).trans (h1.2 j hj)⟩

/-- `Kept` with one writable memory object `id`. -/
def KeptX (id : Nat) (P : List String) (rt rt' : Runtime) : Prop :=
  MemFrameX id rt rt' ∧ rt'.locals.length = rt.locals.length ∧ ∀ x ∈ P, KeepsX x rt.locals rt'.locals

theorem Kept.toX {P : List String} {rt rt' : Runtime} (id : Nat) (h : Kept P rt rt') : KeptX id P rt rt' :=
  ⟨MemFrame.toX id h.1, h.2.1, h.2.2⟩

theorem KeptX.refl (id : Nat) (P : List String) (rt : Runtime) : KeptX id P rt rt :=
  Kept.toX id (Kept.refl P rt)

theorem KeptX.trans {id : Nat} {P : List String} {a b c : Runtime} (h1 : KeptX id P a b)
    (h2 : KeptX id P b c) : KeptX id P a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, fun x hx => (h1.2.2 x hx).trans (h2.2.2 x hx)⟩

theorem KeptX.mono {id : Nat} {P Q : List String} {a b : Runtime} (h : KeptX id Q a b)
    (hPQ : ∀ x ∈ P, x ∈ Q) : KeptX id P a b :=
  ⟨h.1, h.2.1, fun x hx => h.2.2 x (hPQ x hx)⟩

theorem KeptX.ne_nil {id : Nat} {P : List String} {rt rt1 : Runtime} (h : KeptX id P rt rt1)
    (hL : rt.locals ≠ []) : rt1.locals ≠ [] := by
  intro h0; apply hL; have := h.2.1; rw [h0] at this; exact List.eq_nil_of_length_eq_zero this.symm

theorem SPInv.of_keptX {id : Nat} {P sp : List String} {rt rt' : Runtime} (h : SPInv sp rt)
    (hk : KeptX id P rt rt') (hsp : ∀ y ∈ sp, y ∈ P) : SPInv sp rt' := by
  intro y hy; obtain ⟨v, hv, hs⟩ := h y hy
  exact ⟨v, ((hk.2.2 y (hsp y hy)).lookup).trans hv, hs⟩

/-- Result invariant for a producer body with writable fresh object `id`:
    on `.returned rt' vs`, the returned list is ONLY `[Value.memoryRef id]`! -/
def ResP (id : Nat) (P : List String) (rt : Runtime) : Result → Prop
  | .normal rt' => KeptX id P rt rt'
  | .returned rt' vs => KeptX id P rt rt' ∧ vs = [.memoryRef id]
  | .broke rt' => KeptX id P rt rt'
  | .continued rt' => KeptX id P rt rt'
  | .reverted _ _ => True
  | .selfdestructed _ => True

theorem ResP.trans {id : Nat} {P : List String} {rt rt1 : Runtime} {r : Result} (h1 : KeptX id P rt rt1)
    (h2 : ResP id P rt1 r) : ResP id P rt r := by
  cases r with
  | returned _ _ => exact ⟨h1.trans h2.1, h2.2⟩
  | reverted _ _ | selfdestructed _ => trivial
  | _ => exact h1.trans h2

theorem ResP.mono {id : Nat} {P Q : List String} {rt : Runtime} {r : Result} (h : ResP id Q rt r)
    (hPQ : ∀ x ∈ P, x ∈ Q) : ResP id P rt r := by
  cases r with
  | returned _ _ => exact ⟨KeptX.mono h.1 hPQ, h.2⟩
  | reverted _ _ | selfdestructed _ => trivial
  | _ => exact KeptX.mono h hPQ

theorem ResP.popAny {id : Nat} {P : List String} {rt : Runtime} {f : Frame} {r : Result}
    (h : ResP id P { rt with locals := f :: rt.locals } r) :
    ResP id P rt (r.mapRuntime Runtime.popScope) := by
  cases r with
  | returned _ _ =>
      exact ⟨⟨⟨h.1.1.1, fun j hj hne => h.1.1.2 j hj hne⟩,
        by simp [Runtime.popScope, h.1.2.1], fun x hx => KeepsX.popAny (h.1.2.2 x hx)⟩, h.2⟩
  | reverted _ _ | selfdestructed _ => trivial
  | _ =>
      exact ⟨⟨h.1.1, fun j hj hne => h.1.2 j hj hne⟩,
        by simp [Runtime.popScope, h.2.1], fun x hx => KeepsX.popAny (h.2.2 x hx)⟩

/-! ## In-place cell store (`r.i = e`) -/

theorem storeMemory_X {rt u : Runtime} {id : Nat} {v : Value} (h : rt.storeMemory? id v = some u) :
    MemFrameX id rt u ∧ u.locals = rt.locals := by
  unfold Runtime.storeMemory? at h; split at h
  · cases h; have hS := MemFrame.storedValue rt v
    refine ⟨⟨hS.1, fun j hj hne => ?_⟩, by simp [storedValue_locals]⟩
    rw [← hS.2 j hj]
    simp [Runtime.loadMemory?, MemoryMap.lookup?, MemoryMap.insertLoop, Std.HashMap.getElem?_insert,
      beq_iff_eq, Ne.symm hne]
  · cases h

theorem memoryStoreValue_frame (rt : Runtime) (v : Value) :
    MemFrame rt (rt.memoryStoreValue v).1 ∧ (rt.memoryStoreValue v).1.locals = rt.locals := by
  unfold Runtime.memoryStoreValue; split
  · exact ⟨MemFrame.refl rt, rfl⟩
  · split
    · exact ⟨(MemFrame.storedValue rt v).trans (MemFrame.alloc _ _), by simp [Runtime.allocMemory, storedValue_locals]⟩
    · exact ⟨MemFrame.refl rt, rfl⟩

theorem storeCell_X {ctx : Context} {ss : Bool} {id : Nat} {w : Word} {v : Value} {rt u : Runtime}
    (P : List String) (hu : assignStore ctx ss (.valueIndex (.memoryCell id) w) v rt = .ok u) :
    KeptX id P rt u := by
  have hw : (ResolvedLValue.valueIndex (.memoryCell id) w).write ctx rt v = .ok u := by
    cases ss <;> simpa [assignStore, ResolvedLValue.asStoragePath?] using hu
  simp only [ResolvedLValue.write, bind, Except.bind] at hw
  repeat' (first | (split at hw) | (cases hw))
  unfold ResolvedLValue.writeContainer at hw; split at hw
  · cases hw; rename_i u' hu'
    obtain ⟨hX, hl⟩ := storeMemory_X hu'; obtain ⟨hF, hl2⟩ := memoryStoreValue_frame rt v
    exact ⟨(MemFrame.toX id hF).trans hX, by rw [hl, hl2], fun x _ => by rw [hl, hl2]; exact KeepsX.refl x _⟩
  · cases hw

private theorem wordEvalA {ctx : Context} {ans : Answerer} {fuel : Nat} {rt rt' : Runtime} {w : Word}
    {v : Value} (h : runAns ans (Expr.evalFuel fuel ctx rt (.word w)) = .ok (v, rt')) :
    v = .word (normWord w) ∧ rt' = rt := by
  cases fuel with
  | zero => rw [Expr.evalFuel] at h; cases h
  | succ _ => rw [Expr.evalFuel] at h; cases h; exact ⟨rfl, rfl⟩

private theorem resolveVarLocalA {ctx : Context} {ans : Answerer} {fuel : Nat} {rt r1 : Runtime}
    {y : String} {bt : ResolvedLValue} {v : Value} (hb : rt.lookupStorageBase? y = none)
    (hy : rt.lookupLocal? y = some v)
    (h : runAns ans (Expr.resolveLValueFuel fuel ctx rt (.var y)) = .ok (bt, r1)) :
    bt = .local y ∧ r1 = rt := by
  cases fuel with
  | zero => rw [Expr.resolveLValueFuel] at h; cases h
  | succ _ =>
      rw [Expr.resolveLValueFuel] at h; try dsimp only at h
      rw [hb] at h; dsimp only at h; rw [hy] at h; cases h; exact ⟨rfl, rfl⟩

theorem resolveCell_A {ctx : Context} {ans : Answerer} {rt r2 : Runtime} {y : String} {w : Word}
    {t : ResolvedLValue} {id : Nat} (hy : rt.lookupLocal? y = some (.memoryRef id))
    (h : runAns ans ((LValue.index (.var y) (.word w)).resolveWithRuntime ctx rt).caught = .ok (.ok (t, r2))) :
    r2 = rt ∧ ∃ w', t = .valueIndex (.memoryCell id) w' := by
  have h' := runAns_caught_elim h
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr] at h'
  rw [Expr.resolveLValueFuel] at h'; dsimp only at h'
  obtain ⟨⟨bt, r1⟩, h1, h2⟩ := runAns_bind_ok h'
  have hb : rt.lookupStorageBase? y = none := by unfold Runtime.lookupStorageBase?; rw [hy]
  obtain ⟨rfl, rfl⟩ := resolveVarLocalA hb hy h1
  obtain ⟨⟨iv, r3⟩, h3, h4⟩ := runAns_bind_ok h2
  obtain ⟨rfl, rfl⟩ := wordEvalA h3; dsimp only at h4
  obtain ⟨iw, h5, h6⟩ := runAns_bind_ok h4; have h5' := runAns_liftM_ok h5; cases h5'
  obtain ⟨rv, h7, h8⟩ := runAns_bind_ok h6; have h7' := runAns_liftM_ok h7
  simp only [ResolvedLValue.readRaw, hy] at h7'; cases h7'; cases h8; exact ⟨rfl, _, rfl⟩

private theorem rhs_pureA {ctx : Context} {ans : Answerer} {rt r1 : Runtime} {b : Bool} {e : CExpr} {v : Value}
    (hm : pureE e = true)
    (h : runAns ans (if b = true then Expr.evalMemoryRefPreserving ctx rt e else Expr.eval ctx rt e).caught =
      .ok (.ok (v, r1))) : r1 = rt := by
  have h' := runAns_caught_elim h; split at h'
  · exact evalMemRefA hm h'
  · exact evalFuelA hm h'

private theorem assignCell_X {table : FunctionTable} {ctx : Context} {ans : Answerer} {n id : Nat}
    {P : List String} {rt : Runtime} {res : Result} {r : String} {w : Word} {e : CExpr}
    (hr : rt.lookupLocal? r = some (.memoryRef id)) (hm : pureE e = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign (.index (.var r) (.word w)) e)) = .ok res) :
    ResP id P rt res := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨val, r1⟩
      have hr1 := rhs_pureA hm h1; subst r1; dsimp only at h2
      obtain ⟨v2, h3, h4⟩ := runAns_bind_ok h2
      cases v2 with
      | error _ => cases h4; trivial
      | ok q =>
          rcases q with ⟨t, r2⟩
          obtain ⟨hr2, w', rfl⟩ := resolveCell_A hr h3; subst r2; dsimp only at h4
          split at h4
          · rename_i u hu; cases h4; exact storeCell_X (ss := _) P hu
          · cases h4; trivial

/-! ## Producer body checker `prodS` and `producerOK` (L6) -/

/-- Default-deny check that a statement contains no `returnValues` (for the pre-localization prefix
    and the `frameS` fallback inside `prodS`). -/
def noRetS : Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .skip => true
  | _ + 1, .varDecl _ _ _ => true
  | _ + 1, .memoryVarDecl _ _ _ => true
  | _ + 1, .memoryLocalize _ _ => true
  | _ + 1, .requireCustom _ _ _ => true
  | _ + 1, .revert _ _ => true
  | _ + 1, .emitEvent _ _ => true
  | _ + 1, .storageAlias _ _ => true
  | _ + 1, .storageAliasFrom _ _ => true
  | _ + 1, .storageAliasAssignFrom _ _ => true
  | _ + 1, .storageAliasAssignSlot _ _ _ => true
  | _ + 1, .storageAliasPath _ _ _ => true
  | _ + 1, .storageAliasFromPath _ _ _ => true
  | _ + 1, .storageAliasAssignFromPath _ _ _ => true
  | _ + 1, .assign _ _ => true
  | _ + 1, .internalCall _ _ _ => true
  | k + 1, .block ss => ss.all (noRetS k)
  | k + 1, .unchecked b => noRetS k b
  | k + 1, .ifElse _ t e => noRetS k t && noRetS k e
  | k + 1, .captureReturn _ b => noRetS k b
  | _ + 1, _ => false

/-- **Producer post-localization body checker**: allows everything `frameS` allows (with `noRetS`
    on the fallback), PLUS in-place field writes `r.i = e`, PLUS `returnValues [.var r]` ONLY. -/
def prodS (table : FunctionTable) (r : String) : List String → List String → Nat → CStmt → Bool
  | _, _, 0, _ => false
  | P, sp, k + 1, .block ss => frameLWith (fun P' sp' s => prodS table r P' sp' k s) P sp ss
  | P, sp, k + 1, .unchecked b => prodS table r P sp k b
  | P, sp, k + 1, .ifElse c t e => pureE c && prodS table r P sp k t && prodS table r P sp k e
  | P, sp, k + 1, .captureReturn outs b => outsOK P outs && noRetS (k + 1) b && prodS table r P sp k b
  | _, _, _ + 1, .returnValues [.var y] => y == r
  | _, _, _ + 1, .returnValues _ => false
  | _, sp, _ + 1, .assign (.index (.var y) (.word _)) e =>
      if y == r then pureE e else sp.contains y && pureE e
  | P, sp, k + 1, s => noRetS (k + 1) s && frameS table P sp (k + 1) s

/-- Split a producer body `.block ss` at the first `memoryLocalize ty' r` into `(pre, ty', rest)`. -/
def splitLocalize? (r : String) : List CStmt → Option (List CStmt × Ty × List CStmt)
  | [] => none
  | s :: rest =>
      match s with
      | .memoryLocalize ty' r' =>
          if r' == r then some ([], ty', rest)
          else (splitLocalize? r rest).map fun (p, t, q) => (s :: p, t, q)
      | _ => (splitLocalize? r rest).map fun (p, t, q) => (s :: p, t, q)

theorem splitLocalize?_eq {r : String} : ∀ {ss pre rest : List CStmt} {ty' : Ty},
    splitLocalize? r ss = some (pre, ty', rest) → ss = pre ++ [.memoryLocalize ty' r] ++ rest
  | [], _, _, _, h => by simp [splitLocalize?] at h
  | s :: ss, pre, rest, ty', h => by
      unfold splitLocalize? at h
      split at h
      · split at h
        · rename_i heq; simp only [beq_iff_eq] at heq; cases h; simp [heq]
        · obtain ⟨⟨p, t, q⟩, hp, hq⟩ := Option.map_eq_some_iff.mp h; cases hq; simp [splitLocalize?_eq hp]
      · obtain ⟨⟨p, t, q⟩, hp, hq⟩ := Option.map_eq_some_iff.mp h; cases hq; simp [splitLocalize?_eq hp]

/-- **Producer side condition (L6)**:
    * `memParamsOK G`: every memory-ref parameter is a flat struct and read-only;
    * exactly one return `b`, which is a word-flat memory struct (`!b.isStorageRef`, not a param);
    * body is `.block (pre ++ [.memoryLocalize ty' b.name] ++ rest)` where `ty'` is word-flat with
      the same arity as `b.ty`, `pre` passes `frameS` protecting `b.name` with `noRetS`, and `rest`
      passes `prodS` protecting `b.name`. -/
def producerOK (table : FunctionTable) (k : Nat) (G : InternalFunction) : Bool :=
  memParamsOK G &&
  match G.returns with
  | [b] =>
      wordFlatTy b.ty && !b.isStorageRef && !(G.params.map (·.name)).contains b.name &&
      match G.body with
      | .block ss =>
          match splitLocalize? b.name ss with
          | some (pre, ty', rest) =>
              wordFlatTy ty' && tupleArity ty' == tupleArity b.ty &&
              pre.all (noRetS (k + 1)) &&
              frameLWith (fun P' sp' s => frameS table P' sp' k s) [b.name] [] pre &&
              frameLWith (fun P' sp' s => prodS table b.name P' sp' k s) [b.name] [] rest
          | none => false
      | _ => false
  | _ => false

/-! ## Soundness of `noRetS`, `prodS`, and `producerOK` (L6) -/

private theorem noRetS_internalCall {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {rt rt' : Runtime} {outs : List String} {fn : String} {args : List CExpr} {vs : List Value}
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.internalCall outs fn args)) = .ok (.returned rt' vs)) : False := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, _, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2
  | ok p =>
      rcases p with ⟨vs1, r1⟩; dsimp only at h2
      cases hlu : table.lookup? fn with
      | none => simp only [hlu] at h2; cases h2
      | some fn' =>
          simp only [hlu] at h2
          cases hen : internalCallEnter? fn' vs1 r1 with
          | none => simp only [hen] at h2; cases h2
          | some pIn =>
              obtain ⟨_, _⟩ := pIn; simp only [hen] at h2
              obtain ⟨res1, _, hb2⟩ := runAns_bind_ok h2
              cases res1 <;> (simp only [internalCallFinish] at hb2; repeat' (first | (split at hb2) | (cases hb2)))
              all_goals (unfold internalCallAssign at hb2; split at hb2 <;> (try split at hb2) <;> cases hb2)

private theorem noRetS_match_except {ans : Answerer} {rt rt' : Runtime} {vs : List Value}
    (e : Except RevertData Runtime)
    (h : runAns ans (match e with | .ok u => pure (Result.normal u) | .error err => pure (Result.reverted rt err)) =
      .ok (.returned rt' vs)) : False := by
  cases e <;> cases h

private theorem noRetS_assign {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {rt rt' : Runtime} {lv : LValue} {e : CExpr} {vs : List Value}
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign lv e)) = .ok (.returned rt' vs)) : False := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h
  · split at h
    · split at h <;> cases h
    · obtain ⟨v1, _, h2⟩ := runAns_bind_ok h; cases v1 <;> (try cases h2)
      obtain ⟨v2, _, h4⟩ := runAns_bind_ok h2; cases v2 <;> (try cases h4)
      exact noRetS_match_except _ h4
  · obtain ⟨v1, _, h2⟩ := runAns_bind_ok h; cases v1 <;> (try cases h2)
    obtain ⟨v2, _, h4⟩ := runAns_bind_ok h2; cases v2 <;> (try cases h4)
    exact noRetS_match_except _ h4

private theorem noRetS_memDecl {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {rt rt' : Runtime} {ty : Ty} {y : String} {oe : Option CExpr} {vs : List Value}
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.memoryVarDecl ty y oe)) = .ok (.returned rt' vs)) : False := by
  cases oe with
  | none => rw [Stmt.eval] at h; dsimp only at h; split at h <;> cases h
  | some _ =>
      rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, _, h2⟩ := runAns_bind_ok h
      cases v1 with
      | error _ => cases h2
      | ok p =>
          rcases p with ⟨a, b, _⟩
          cases a with
          | some _ => dsimp only at h2; cases h2
          | none =>
              cases b with
              | some _ => dsimp only at h2; split at h2 <;> cases h2
              | none =>
                  dsimp only at h2; obtain ⟨v2, _, h4⟩ := runAns_bind_ok h2
                  cases v2 with
                  | error _ => cases h4
                  | ok _ => dsimp only at h4; split at h4 <;> cases h4

private theorem noRetS_varDecl {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {rt rt' : Runtime} {ty : Ty} {y : String} {oe : Option CExpr} {vs : List Value}
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.varDecl ty y oe)) = .ok (.returned rt' vs)) : False := by
  cases oe with
  | none => rw [Stmt.eval] at h; cases h
  | some _ =>
      rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, _, h2⟩ := runAns_bind_ok h
      cases v1 with | error _ => cases h2 | ok _ => dsimp only at h2; split at h2 <;> cases h2

private theorem noRetS_simple {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {rt rt' : Runtime} {s : CStmt} {vs : List Value}
    (hleaf : match s with
      | .skip | .memoryLocalize _ _ | .requireCustom _ _ _ | .revert _ _ | .emitEvent _ _
      | .storageAlias _ _ | .storageAliasFrom _ _ | .storageAliasAssignFrom _ _
      | .storageAliasAssignSlot _ _ _ | .storageAliasPath _ _ _ | .storageAliasFromPath _ _ _
      | .storageAliasAssignFromPath _ _ _ => True
      | _ => False)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt s) = .ok (.returned rt' vs)) : False := by
  cases s <;> (try cases hleaf) <;>
    (rw [Stmt.eval] at h; dsimp only at h;
     repeat' (first | (cases h) | (split at h) | (obtain ⟨_, _, h⟩ := runAns_bind_ok h)))

private theorem noRetS_eval {table : FunctionTable} {ans : Answerer}
    {k : Nat} : ∀ {ctx : Context} {n : Nat} {rt : Runtime} {s : CStmt} {rt' : Runtime} {vs : List Value},
      noRetS k s = true → runAns ans (Stmt.eval n table ctx rt s) = .ok (.returned rt' vs) → False := by
  induction k with
  | zero => intro _ _ _ _ _ _ hn _; simp [noRetS] at hn
  | succ k ih =>
      intro ctx n rt s rt' vs hn h
      cases n with
      | zero => rw [Stmt.eval] at h; cases h
      | succ n =>
          cases s with
          | block ss =>
              simp only [noRetS] at hn; rw [Stmt.eval] at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
              cases r1 with
              | returned rt1 vs1 =>
                  suffices ∀ rt0, ss.all (noRetS k) = true →
                      runAns ans (Stmt.evalList n table ctx rt0 ss) = .ok (.returned rt1 vs1) → False from
                    this rt.pushScope hn h1
                  clear h h1 h2 hn rt rt' vs
                  induction ss with
                  | nil => intro _ _ h1; rw [Stmt.evalList] at h1; cases h1
                  | cons hd tl ihL =>
                      intro rt0 hn h1
                      simp only [List.all_cons, Bool.and_eq_true] at hn
                      rw [Stmt.evalList] at h1; obtain ⟨ra, ha, hb⟩ := runAns_bind_ok h1
                      cases ra with
                      | normal rta => exact ihL rta hn.2 hb
                      | returned _ _ => cases hb; exact ih hn.1 ha
                      | _ => cases hb
              | _ => cases h2
          | unchecked _ => simp only [noRetS] at hn; rw [Stmt.eval] at h; dsimp only at h; exact ih hn h
          | ifElse _ _ _ =>
              simp only [noRetS, Bool.and_eq_true] at hn; rw [Stmt.eval] at h; dsimp only at h
              obtain ⟨v1, _, h2⟩ := runAns_bind_ok h; cases v1 <;> (try cases h2)
              dsimp only at h2; split at h2 <;> (try cases h2); split_ifs at h2
              · exact ih hn.1 h2
              · exact ih hn.2 h2
          | captureReturn _ _ =>
              simp only [noRetS] at hn; rw [Stmt.eval] at h; dsimp only at h
              obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
              cases r1 with | returned _ _ => exact ih hn h1 | _ => cases h2
          | internalCall _ _ _ => exact noRetS_internalCall h
          | assign _ _ => exact noRetS_assign h
          | varDecl _ _ _ => exact noRetS_varDecl h
          | memoryVarDecl _ _ _ => exact noRetS_memDecl h
          | skip | memoryLocalize _ _ | requireCustom _ _ _ | revert _ _ | emitEvent _ _
          | storageAlias _ _ | storageAliasFrom _ _ | storageAliasAssignFrom _ _
          | storageAliasAssignSlot _ _ _ | storageAliasPath _ _ _ | storageAliasFromPath _ _ _
          | storageAliasAssignFromPath _ _ _ => exact noRetS_simple trivial h
          | _ => simp [noRetS] at hn

private theorem noRetL_eval {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {k n : Nat} {rt : Runtime} {ss : List CStmt} {rt' : Runtime} {vs : List Value}
    (hn : ss.all (noRetS k) = true)
    (h : runAns ans (Stmt.evalList n table ctx rt ss) = .ok (.returned rt' vs)) : False := by
  induction ss generalizing rt with
  | nil => rw [Stmt.evalList] at h; cases h
  | cons _ _ ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hn
      rw [Stmt.evalList] at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
      cases r1 with
      | normal _ => exact ih hn.2 h2
      | returned _ _ => cases h2; exact noRetS_eval hn.1 h1
      | _ => cases h2

private theorem resF_noRet_toP {id : Nat} {P : List String} {rt : Runtime} {r : Result}
    (hf : ResF P rt r) (hn : ∀ rt' vs, r = .returned rt' vs → False) : ResP id P rt r := by
  cases r with
  | returned rt' vs => exact absurd rfl (hn rt' vs)
  | reverted _ _ | selfdestructed _ => trivial
  | _ => exact Kept.toX id hf

private def PSoundAt (table : FunctionTable) (r : String) (id : Nat) (k : Nat) : Prop :=
  ∀ (n : Nat) (ctx : Context) (ans : Answerer) (P sp : List String) (rt : Runtime) (s : CStmt) (res : Result),
    prodS table r P sp k s = true → r ∈ P → rt.lookupLocal? r = some (.memoryRef id) →
    (∀ y ∈ sp, y ∈ P) → SPInv sp rt → rt.locals ≠ [] →
    runAns ans (Stmt.eval n table ctx rt s) = .ok res → ResP id P rt res

private def PSoundLAt (table : FunctionTable) (r : String) (id : Nat) (k : Nat) : Prop :=
  ∀ (n : Nat) (ctx : Context) (ans : Answerer) (P sp : List String) (rt : Runtime) (ss : List CStmt)
    (res : Result), frameLWith (fun P' sp' s => prodS table r P' sp' k s) P sp ss = true →
    r ∈ P → rt.lookupLocal? r = some (.memoryRef id) →
    (∀ y ∈ sp, y ∈ P) → SPInv sp rt → rt.locals ≠ [] →
    runAns ans (Stmt.evalList n table ctx rt ss) = .ok res → ResP id P rt res

private theorem pSoundL_of {table : FunctionTable} {r : String} {id k : Nat}
    (hS : PSoundAt table r id k) : PSoundLAt table r id k := by
  intro n ctx ans P sp rt ss
  induction ss generalizing P sp rt with
  | nil => intro res _ _ _ _ _ _ h; rw [Stmt.evalList] at h; cases h; exact KeptX.refl id P rt
  | cons s ss ih =>
      intro res hm hrP hrt hsp hI hL h
      simp only [frameLWith, Bool.and_eq_true] at hm
      rw [Stmt.evalList] at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
      have hs1 := hS n ctx ans P sp rt s r1 hm.1 hrP hrt hsp hI hL h1
      cases r1 with
      | normal rt1 =>
          have hk : KeptX id P rt rt1 := hs1
          have hrt1 : rt1.lookupLocal? r = some (.memoryRef id) := ((hk.2.2 r hrP).lookup).trans hrt
          cases hal : aliasDecl? s with
          | none =>
              simp only [hal] at hm
              exact ResP.trans hk (ih P sp rt1 res hm.2 hrP hrt1 hsp (hI.of_keptX hk hsp) (KeptX.ne_nil hk hL) h2)
          | some y =>
              simp only [hal] at hm
              have hsrc : ∃ src, s = .storageAliasFrom y src := by
                cases s <;> simp [aliasDecl?] at hal; subst hal; exact ⟨_, rfl⟩
              obtain ⟨src, rfl⟩ := hsrc
              have hI' : SPInv (y :: sp) rt1 := by
                intro z hz; rcases List.mem_cons.mp hz with rfl | hz
                · cases n with
                  | zero => rw [Stmt.eval] at h1; cases h1
                  | succ _ =>
                      rw [Stmt.eval] at h1; dsimp only at h1; split at h1
                      · rename_i base _; cases h1; exact ⟨base.toRefValue, lookup_declare_self_val _ _ _, by cases base <;> rfl⟩
                      · cases h1
                · exact hI.of_keptX hk hsp z hz
              have hr := ih (y :: P) (y :: sp) rt1 res hm.2 (List.mem_cons_of_mem _ hrP) hrt1
                (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz
                                · exact List.mem_cons_self
                                · exact List.mem_cons_of_mem _ (hsp z hz)) hI' (KeptX.ne_nil hk hL) h2
              exact ResP.trans hk (ResP.mono hr (fun z hz => List.mem_cons_of_mem _ hz))
      | _ => cases h2; exact hs1

private theorem returnVar_P {table : FunctionTable} {ctx : Context} {ans : Answerer} {n id : Nat}
    {P : List String} {rt : Runtime} {res : Result} {r : String}
    (hr : rt.lookupLocal? r = some (.memoryRef id))
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.returnValues [.var r])) = .ok res) :
    ResP id P rt res := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨vs, r1⟩
      have h' := runAns_caught_elim h1
      simp only [Expr.evalReturnList] at h'
      rw [Expr.evalReturnListFuel.eq_def] at h'; dsimp only at h'
      obtain ⟨⟨v, ra⟩, ha1, ha2⟩ := runAns_bind_ok h'
      unfold Expr.evalReturnValue at ha1; simp only [Runtime.lookupMemoryRef?, hr] at ha1; cases ha1
      obtain ⟨⟨vs', rb⟩, hb1, hb2⟩ := runAns_bind_ok ha2
      rw [Expr.evalReturnListFuel.eq_def] at hb1; cases hb1; cases hb2; cases h2
      exact ⟨KeptX.refl id P rt, rfl⟩

private theorem pSound_assign {table : FunctionTable} {r : String} {id k n : Nat}
    {ctx : Context} {ans : Answerer} {P sp : List String} {rt : Runtime} {lv : LValue} {e : CExpr} {res : Result}
    (hm : prodS table r P sp (k + 1) (.assign lv e) = true) (hrt : rt.lookupLocal? r = some (.memoryRef id))
    (hsp : ∀ y ∈ sp, y ∈ P) (hI : SPInv sp rt) (hL : rt.locals ≠ [])
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign lv e)) = .ok res) : ResP id P rt res := by
  cases lv with
  | index base idx =>
      cases base with
      | var y =>
          cases idx with
          | word w =>
              simp only [prodS] at hm; split at hm
              · rename_i hy; simp only [beq_iff_eq] at hy; subst hy; exact assignCell_X hrt hm h
              · simp only [Bool.and_eq_true] at hm
                have hfS : frameS table P sp (k + 1) (.assign (.index (.var y) (.word w)) e) = true := by
                  simp only [frameS, hm.1, hm.2, Bool.and_self]
                exact resF_noRet_toP (frameS_eval hfS hsp hI hL h) (fun _ _ hEq => noRetS_eval (k := 1) rfl (hEq ▸ h))
          | _ =>
              simp only [prodS, Bool.and_eq_true] at hm
              exact resF_noRet_toP (frameS_eval hm.2 hsp hI hL h) (fun _ _ hEq => noRetS_eval hm.1 (hEq ▸ h))
      | _ =>
          simp only [prodS, Bool.and_eq_true] at hm
          exact resF_noRet_toP (frameS_eval hm.2 hsp hI hL h) (fun _ _ hEq => noRetS_eval hm.1 (hEq ▸ h))
  | _ =>
      simp only [prodS, Bool.and_eq_true] at hm
      exact resF_noRet_toP (frameS_eval hm.2 hsp hI hL h) (fun _ _ hEq => noRetS_eval hm.1 (hEq ▸ h))

private theorem pSound_step {table : FunctionTable} {r : String} {id k : Nat}
    (hS : PSoundAt table r id k) (hSL : PSoundLAt table r id k) : PSoundAt table r id (k + 1) := by
  intro n ctx ans P sp rt s res hm hrP hrt hsp hI hL h
  cases n with
  | zero => rw [Stmt.eval] at h; cases h
  | succ n =>
      cases s with
      | block ss =>
          rw [Stmt.eval] at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h; cases h2; simp only [prodS] at hm
          have hrt' : rt.pushScope.lookupLocal? r = some (.memoryRef id) := by
            simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hrt
          exact ResP.popAny (f := []) (hSL n ctx ans P sp rt.pushScope ss r1 hm hrP hrt' hsp (SPInv.push hI) (List.cons_ne_nil _ _) h1)
      | unchecked b =>
          rw [Stmt.eval] at h; simp only [prodS] at hm; exact hS n _ ans P sp rt b res hm hrP hrt hsp hI hL h
      | ifElse _ t e =>
          simp only [prodS, Bool.and_eq_true] at hm; rw [Stmt.eval] at h; dsimp only at h
          obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h; cases v1 <;> (try cases h2; trivial)
          rename_i p; rcases p with ⟨_, r1⟩; have hr1 := evalFuelA hm.1.1 (runAns_caught_elim h1); subst r1
          dsimp only at h2; split at h2 <;> (try cases h2; trivial); split_ifs at h2
          · exact hS n ctx ans P sp rt t res hm.1.2 hrP hrt hsp hI hL h2
          · exact hS n ctx ans P sp rt e res hm.2 hrP hrt hsp hI hL h2
      | captureReturn _ b =>
          simp only [prodS, Bool.and_eq_true] at hm; rw [Stmt.eval] at h; dsimp only at h
          obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
          have hs := hS n ctx ans P sp rt b r1 hm.2 hrP hrt hsp hI hL h1
          cases r1 with | returned _ _ => exact absurd h1 (noRetS_eval hm.1.2) | _ => cases h2; exact hs
      | returnValues es =>
          cases es with
          | cons e rest =>
              cases rest with
              | nil =>
                  cases e with
                  | var _ => simp only [prodS, beq_iff_eq] at hm; subst hm; exact returnVar_P hrt h
                  | _ => simp [prodS] at hm
              | cons _ _ => simp [prodS] at hm
          | nil => simp [prodS] at hm
      | assign _ _ => exact pSound_assign hm hrt hsp hI hL h
      | _ =>
          simp only [prodS, Bool.and_eq_true] at hm
          exact resF_noRet_toP (frameS_eval hm.2 hsp hI hL h) (fun _ _ hEq => noRetS_eval hm.1 (hEq ▸ h))

private theorem pSound_all (table : FunctionTable) (r : String) (id : Nat) : ∀ k, PSoundAt table r id k
  | 0 => fun _ _ _ _ _ _ _ _ hm => by simp [prodS] at hm
  | k + 1 => pSound_step (pSound_all table r id k) (pSoundL_of (pSound_all table r id k))

private theorem evalList_append_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {rt : Runtime} {s1 s2 : List CStmt} {r : Result}
    (h : runAns ans (Stmt.evalList n table ctx rt (s1 ++ s2)) = .ok r) :
    ∃ r1, runAns ans (Stmt.evalList n table ctx rt s1) = .ok r1 ∧
      match r1 with
      | .normal rt1 => runAns ans (Stmt.evalList n table ctx rt1 s2) = .ok r
      | _ => r = r1 := by
  induction s1 generalizing rt with
  | nil => exact ⟨.normal rt, by rw [Stmt.evalList]; rfl, h⟩
  | cons s ss ih =>
      rw [List.cons_append, Stmt.evalList] at h; obtain ⟨ra, ha, hb⟩ := runAns_bind_ok h
      cases ra with
      | normal rta =>
          obtain ⟨r1, h1, h2⟩ := ih hb
          exact ⟨r1, by rw [Stmt.evalList, runAns_bind, ha]; exact h1, h2⟩
      | returned _ _ => cases hb; exact ⟨_, by rw [Stmt.evalList, runAns_bind, ha]; rfl, rfl⟩
      | broke _ => cases hb; exact ⟨_, by rw [Stmt.evalList, runAns_bind, ha]; rfl, rfl⟩
      | continued _ => cases hb; exact ⟨_, by rw [Stmt.evalList, runAns_bind, ha]; rfl, rfl⟩
      | reverted _ _ => cases hb; exact ⟨_, by rw [Stmt.evalList, runAns_bind, ha]; rfl, rfl⟩
      | selfdestructed _ => cases hb; exact ⟨_, by rw [Stmt.evalList, runAns_bind, ha]; rfl, rfl⟩

/-- Post-condition of a fresh-return producer callee. -/
def ProdRes (rtIn : Runtime) (r : String) : Result → Prop
  | .normal rt1 => MemFrame rtIn rt1 ∧ ∃ id, rtIn.nextMemory ≤ id ∧ id < rt1.nextMemory ∧
      rt1.lookupLocal? r = some (.memoryRef id)
  | .returned rt1 vs => MemFrame rtIn rt1 ∧ ∃ id, rtIn.nextMemory ≤ id ∧ id < rt1.nextMemory ∧
      vs = [.memoryRef id]
  | _ => True

private theorem producer_after_pre {table : FunctionTable} {ctx : Context} {ans : Answerer} {k n : Nat}
    {ts ts' : List Ty} {r : String} {rtIn rt1 : Runtime} {rest : List CStmt} {r1 : Result}
    (hwf : wordFlatTy (.tuple ts) = true) (hwf' : wordFlatTy (.tuple ts') = true) (hlen : ts'.length = ts.length)
    (hk1 : Kept [r] rtIn.pushScope rt1) (hb0 : rtIn.lookupLocal? r = some (Ty.tuple ts).defaultValue)
    (hrestOK : frameLWith (fun P' sp' s => prodS table r P' sp' k s) [r] [] rest = true)
    (htail : runAns ans (Stmt.evalList n table ctx rt1 ([.memoryLocalize (.tuple ts') r] ++ rest)) = .ok r1) :
    ProdRes rtIn r (r1.mapRuntime Runtime.popScope) := by
  have hb1 : rt1.lookupLocal? r = some (Ty.tuple ts).defaultValue := by
    have h0 := (hk1.2.2 r List.mem_cons_self).lookup
    simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using h0.trans hb0
  have hf0 : frameAt rt1.locals 0 r = none := by
    simpa [Runtime.pushScope, frameAt, Frame.lookup?] using (hk1.2.2 r List.mem_cons_self).2 0
  rw [List.singleton_append, Stmt.evalList] at htail; obtain ⟨rloc, hloc, hrest⟩ := runAns_bind_ok htail
  cases n with
  | zero => rw [Stmt.eval] at hloc; cases hloc
  | succ n' =>
      rw [Stmt.eval] at hloc; dsimp only at hloc
      cases hlm : rt1.localizeMemoryLocal (.tuple ts') r with
      | none => simp only [hlm] at hloc; cases hloc; cases hrest; trivial
      | some rt2 =>
          simp only [hlm] at hloc; cases hloc
          obtain ⟨hnext2, hmf2, hlook2, _, hlen2, hf02⟩ := localizeMemoryLocal_fresh hwf hwf' hlen hb1 hlm
          have hL2 : rt2.locals ≠ [] := by
            intro h0; rw [h0] at hlen2
            exact Kept.ne_nil hk1 (List.cons_ne_nil _ _) (List.eq_nil_of_length_eq_zero hlen2.symm)
          have hrestP := pSoundL_of (pSound_all table r rt1.nextMemory k) (n' + 1) ctx ans
            [r] [] rt2 rest r1 hrestOK List.mem_cons_self hlook2 (fun _ h => by cases h) (SPInv.nil _) hL2 hrest
          have hle : rtIn.nextMemory ≤ rt1.nextMemory := hk1.1.1
          have hmf12 : MemFrame rtIn rt2 := (MemFrame.of_eq rfl rfl).trans (hk1.1.trans hmf2)
          cases r1 with
          | normal rt3 =>
              have hmf3 : MemFrame rtIn rt3.popScope :=
                (MemFrame.trans_freshX hle hmf12 hrestP.1).trans (MemFrame.of_eq rfl rfl)
              have hlt3 : rt1.nextMemory < rt3.popScope.nextMemory :=
                Nat.lt_of_lt_of_le (by rw [hnext2]; exact Nat.lt_succ_self _) hrestP.1.1
              have hf03 : frameAt rt3.locals 0 r = none := ((hrestP.2.2 r List.mem_cons_self).2 0).trans (hf02 hf0)
              have hlook3 : rt3.popScope.lookupLocal? r = some (.memoryRef rt1.nextMemory) := by
                rw [Runtime.popScope, Runtime.lookupLocal?, lookup_popScope_of_frame0_none hf03]
                exact ((hrestP.2.2 r List.mem_cons_self).lookup).trans hlook2
              exact ⟨hmf3, rt1.nextMemory, hle, hlt3, hlook3⟩
          | returned rt3 vs =>
              have hmf3 : MemFrame rtIn rt3.popScope :=
                (MemFrame.trans_freshX hle hmf12 hrestP.1.1).trans (MemFrame.of_eq rfl rfl)
              have hlt3 : rt1.nextMemory < rt3.popScope.nextMemory :=
                Nat.lt_of_lt_of_le (by rw [hnext2]; exact Nat.lt_succ_self _) hrestP.1.1.1
              exact ⟨hmf3, rt1.nextMemory, hle, hlt3, hrestP.2⟩
          | _ => simp [ProdRes, Result.mapRuntime]

/-- **L6 (fresh-return producer soundness, answerer form):**
    For any producer `G` accepted by `producerOK table k G`, executing `G.body` from a callee
    entry runtime `rtIn` where `b.name` starts at `b.ty.defaultValue` (as `initialFrame?` creates):
    * on `.normal rt1`: `MemFrame rtIn rt1` and `b.name` holds a FRESH `memoryRef id`
      with `rtIn.nextMemory ≤ id < rt1.nextMemory`;
    * on `.returned rt1 vs`: `MemFrame rtIn rt1` and `vs = [.memoryRef id]` with
      `rtIn.nextMemory ≤ id < rt1.nextMemory`.
    In both cases, no pre-call object `< rtIn.nextMemory` was modified and `id` is distinct from
    every pre-call object (closing L5 no-escape for producer returns as well). -/
theorem producer_fresh_sound {table : FunctionTable} {ctx : Context} {ans : Answerer} {k n : Nat}
    {G : InternalFunction} {b : BindingDecl} {rtIn : Runtime} {res : Result}
    (hok : producerOK table k G = true) (hret : G.returns = [b])
    (hb0 : rtIn.lookupLocal? b.name = some b.ty.defaultValue)
    (he : runAns ans (Stmt.eval n table ctx rtIn G.body) = .ok res) :
    ProdRes rtIn b.name res := by
  simp only [producerOK, hret, Bool.and_eq_true] at hok
  obtain ⟨_, ⟨⟨⟨hwf, _⟩, _⟩, hbody⟩⟩ := hok
  generalize hGb : G.body = gb at hbody he
  cases gb with
  | block ss =>
      cases hsp : splitLocalize? b.name ss with
      | none => simp [hsp] at hbody
      | some pr =>
          obtain ⟨pre, ty', rest⟩ := pr; simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hbody
          obtain ⟨⟨⟨⟨hwf', har⟩, hnoRet⟩, hpreOK⟩, hrestOK⟩ := hbody
          have hss := splitLocalize?_eq hsp; subst hss
          cases n with
          | zero => rw [Stmt.eval] at he; cases he
          | succ n =>
              rw [Stmt.eval] at he; obtain ⟨r1, h1, hpop⟩ := runAns_bind_ok he; cases hpop
              rw [List.append_assoc] at h1
              obtain ⟨rpre, hpre, htail⟩ := evalList_append_A (s1 := pre) (s2 := [.memoryLocalize ty' b.name] ++ rest) h1
              have hpreF := frameL_eval hpreOK (fun _ h => by cases h) (SPInv.nil _) (List.cons_ne_nil _ _) hpre
              cases rpre with
              | normal rt1 =>
                  cases hty : b.ty with
                  | tuple ts =>
                      cases hty' : ty' with
                      | tuple ts' =>
                          rw [hty] at hwf hb0 har; rw [hty'] at hwf' har htail
                          exact producer_after_pre hwf hwf' har hpreF hb0 hrestOK htail
                      | _ => simp [wordFlatTy, hty'] at hwf'
                  | _ => simp [wordFlatTy, hty] at hwf
              | returned _ _ => exact absurd hpre (noRetL_eval hnoRet)
              | _ => cases htail; simp [ProdRes, Result.mapRuntime]
  | _ => simp at hbody

end VscExt
