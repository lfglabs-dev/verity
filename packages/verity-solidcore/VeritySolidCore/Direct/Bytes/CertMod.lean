import VeritySolidCore.Direct.Bytes.ModSliceSound

/-!
# Certificates for `restricted` entry points (`CertMod`)

A `DFnCertA` certifies an external function guarded by OpenZeppelin 5's `restricted` modifier:
the model's entry prologue (`mstore 64 128` and the parameter guards), the length of the
model's modifier slice, the parameter links, and the post-modifier body certificate, checked
by the existing body checker (`chkStmt`) against the statement SolidCore runs at the
modifier's placeholder `_`.

`chkFnA` is the Bool checker. SolidCore's side is read structurally (`ozModBody?`: parameter
re-cleanups, the `_msgSender()` / `_msgData()` hoists, the `_checkCanCall(caller, data)` call
and the placeholder statement); the callee names it reads are recorded in the certificate so
the soundness theorem can name the callee-table facts (`OzModTable`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-! ## Reading SolidCore's `restricted` entry body -/

/-- Read the modifier's statements (`ozModStmts`) back to the three callee names. -/
def ozModStmts? : List SolidCore.Solidity.Source.Stmt → Option (String × String × String)
  | [Stmt.varDecl Ty.address "_sol_hoist_0" none,
     Stmt.block
       [Stmt.varDecl Ty.address "_ret__msgSender_0" none,
        Stmt.captureReturn ["_ret__msgSender_0"]
          (SolidCore.Solidity.Source.Stmt.internalCall ["_ret__msgSender_0"] nMS []),
        Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret__msgSender_0")],
     Stmt.memoryVarDecl Ty.bytesCalldata "_sol_hoist_1" none,
     Stmt.block
       [Stmt.varDecl Ty.bytesCalldata "_ret__msgData_0" none,
        Stmt.captureReturn ["_ret__msgData_0"] (SolidCore.Solidity.Source.Stmt.internalCall ["_ret__msgData_0"] nMD []),
        Stmt.assign (LValue.var "_sol_hoist_1") (Expr.var "_ret__msgData_0")],
     Stmt.block
       [Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")),
        Stmt.varDecl Ty.bytesCalldata "_ic_arg_1" (some (Expr.var "_sol_hoist_1")),
        Stmt.captureReturn []
          (SolidCore.Solidity.Source.Stmt.internalCall [] nCheck [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1"])]] =>
      some (nMS, nMD, nCheck)
  | _ => none

theorem ozModStmts?_eq {l : List SolidCore.Solidity.Source.Stmt} {nMS nMD nCheck : String}
    (h : ozModStmts? l = some (nMS, nMD, nCheck)) : l = ozModStmts nMS nMD nCheck := by
  unfold ozModStmts? at h
  split at h
  · cases h; rfl
  · cases h

/-- Read a `restricted` entry body: the re-cleanups, the callee names, the placeholder. -/
def ozModBody? : SolidCore.Solidity.Source.Stmt →
    Option (List SolidCore.Solidity.Source.Stmt × (String × String × String) ×
      SolidCore.Solidity.Source.Stmt)
  | .block ss =>
      match ss.getLast? with
      | some (.block [.block inner]) =>
          match inner.getLast?, ozModStmts? inner.dropLast with
          | some post, some ns => some (ss.dropLast, ns, post)
          | _, _ => none
      | _ => none
  | _ => none

theorem ozModBody?_eq {s : SolidCore.Solidity.Source.Stmt}
    {cls : List SolidCore.Solidity.Source.Stmt} {nMS nMD nCheck : String}
    {post : SolidCore.Solidity.Source.Stmt}
    (h : ozModBody? s = some (cls, (nMS, nMD, nCheck), post)) :
    s = ozModBody cls nMS nMD nCheck post := by
  unfold ozModBody? at h
  split at h
  · rename_i ss
    split at h
    · rename_i inner hl
      split at h
      · rename_i p ns hp hn
        cases h
        conv_lhs => rw [split_last hl, split_last hp, ozModStmts?_eq hn]
        rfl
      · cases h
    · cases h
  · cases h

/-! ## Parameters (word, `address` and `bool`) -/

/-- SolidCore parameter `p` is linked by `l` (same name): a `uint256` / `address`, or a `bool`
    linked at width `≤ 1`. -/
def paramsOKA : List LocalLink → List BindingDecl → Bool
  | [], [] => true
  | l :: ls, p :: ps => p.name == l.c && !l.fb32 &&
      (tyEqB p.ty .uint256 || tyEqB p.ty .address || (tyEqB p.ty .bool && decide (l.bits ≤ 1))) &&
      decide (l.bits ≤ 256) && paramsOKA ls ps
  | _, _ => false

theorem coerce_wordA {ty : Ty} {bits w : Nat}
    (h : (tyEqB ty .uint256 || tyEqB ty .address || (tyEqB ty .bool && decide (bits ≤ 1))) = true)
    (hw : w < 2 ^ bits) : ty.coerceValue? (Value.word w) = some (Value.word w) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨h, hb⟩
  · rw [tyEqB_eq h]; rfl
  · rw [tyEqB_eq h]; rfl
  · rw [tyEqB_eq h]
    have hw2 : w < 2 := Nat.lt_of_lt_of_le hw (by
      calc 2 ^ bits ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hb
        _ = 2 := rfl)
    rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> rfl

theorem bindArgs_wordsA {bindings : Env} :
    ∀ {ls : List LocalLink} {ps : List BindingDecl} {ws : List Nat}, paramsOKA ls ps = true →
      ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws →
      BindingDecl.bindArgs? ps (ws.map Value.word) = some (bindFrame ps ws)
  | [], [], [], _, _ => rfl
  | l :: ls, p :: ps, w :: ws, h, ⟨_, hb, ha⟩ => by
      simp only [paramsOKA, Bool.and_eq_true] at h
      simp [BindingDecl.bindArgs?, BindingDecl.bindArg?, coerce_wordA h.1.1.2 hb,
        bindArgs_wordsA h.2 ha, bindFrame]
  | [], [], _ :: _, _, h => by simp [ArgsBound] at h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [paramsOKA] at h
  | _ :: _, _ :: _, [], _, h => by simp [ArgsBound] at h

theorem paramsOKA_mem : ∀ {ls : List LocalLink} {ps : List BindingDecl}, paramsOKA ls ps = true →
    ∀ l ∈ ls, ∃ p ∈ ps, p.name = l.c
  | [], _, _, l, hl => by cases hl
  | l :: ls, p :: ps, h, l', hl' => by
      simp only [paramsOKA, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact ⟨p, List.mem_cons_self .., h.1.1.1.1⟩
      · obtain ⟨q, hq, he⟩ := paramsOKA_mem h.2 l' hl'
        exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
  | _ :: _, [], h, _, _ => by simp [paramsOKA] at h

theorem lookup_bindFrameA {bindings : Env} {rest : Frame} :
    ∀ {ls : List LocalLink} {ps : List BindingDecl} {ws : List Nat}, paramsOKA ls ps = true →
      ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws → (ps.map (·.name)).Nodup →
      ∀ l ∈ ls, Frame.lookup? (bindFrame ps ws ++ rest) l.c =
        some (l.val (lookupValue bindings l.m)) ∧ lookupValue bindings l.m < 2 ^ l.bits
  | [], _, _, _, _, _, l, hl => by cases hl
  | l :: ls, p :: ps, w :: ws, h, ⟨hv, hb, ha⟩, hn, l', hl' => by
      simp only [paramsOKA, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hl' with rfl | hl'
      · simp [bindFrame, Frame.lookup?, LocalLink.val, h.1.1.1.1, h.1.1.1.2, hv, hb]
      · obtain ⟨h1, h2⟩ := lookup_bindFrameA h.2 ha hn.2 l' hl'
        have hne : p.name ≠ l'.c := by
          intro he
          obtain ⟨q, hq, hqe⟩ := paramsOKA_mem h.2 l' hl'
          exact hn.1 (List.mem_map.mpr ⟨q, hq, hqe.trans he.symm⟩)
        simp only [bindFrame, List.zip_cons_cons, List.map_cons, List.cons_append, Frame.lookup?,
          hne, ↓reduceIte]
        exact ⟨h1, h2⟩
  | _ :: _, [], _, h, _, _, _, _ => by simp [paramsOKA] at h
  | _ :: _, _ :: _, [], _, h, _, _, _ => by simp [ArgsBound] at h

/-! ## The certificate and its checker -/

/-- A certificate for a `restricted` entry point (void or returning `rets`). -/
structure DFnCertA where
  /-- the importer's entry guards (argument position, width), after `mstore(64, 128)` -/
  guards : List (Nat × Nat) := []
  /-- the number of model statements of the modifier slice (after the prologue and `preRets`) -/
  slLen : Nat
  /-- the callee names SolidCore's modifier calls: `_msgSender`, `_msgData`, `_checkCanCall` -/
  nMS : String
  nMD : String
  nCheck : String
  /-- SolidCore parameter `i` ↔ model binding `params[i].m`, of width `params[i].bits` -/
  params : List LocalLink := []
  assume : DAssume := {}
  /-- the post-modifier body certificate (void or named-return fall-through) -/
  body : StC
  /-- return types (`[]` = void) -/
  rets : List SolType := []
  /-- named-return `letVar r (literal 0)` statements before the modifier slice -/
  preRets : List String := []
  /-- for explicit `returnValues` inside `captureReturn`: `(prefCert, prefMsLen, retExprCerts)` -/
  retBody : Option (LC × Nat × List (Nat × ECert)) := none
  deriving Repr

/-- The model body after the entry prologue. -/
def DFnCertA.rest (c : DFnCertA) (body : List MStmt) : List MStmt :=
  body.drop (prologueOf (some c.guards) true).length

/-- The model's modifier slice (after any pre-slice named-return initialisers). -/
def DFnCertA.slice (c : DFnCertA) (body : List MStmt) : List MStmt :=
  ((c.rest body).drop c.preRets.length).take c.slLen

/-- The model's post-modifier body (before the final `stop` or `returnValues`). -/
def DFnCertA.post (c : DFnCertA) (body : List MStmt) : List MStmt :=
  (((c.rest body).drop c.preRets.length).drop c.slLen).dropLast

/-- Check leading `letVar r (literal 0)` bindings for named returns before the modifier slice. -/
def chkPreRets : List String → List MStmt → Option (List MStmt)
  | [], ms => some ms
  | r :: rs, .letVar x (.literal 0) :: ms => if x == r then chkPreRets rs ms else none
  | _, _ => none

theorem chkPreRets_eq : ∀ {rs : List String} {ms rest : List MStmt},
    chkPreRets rs ms = some rest → ms = preRetStmts rs ++ rest
  | [], _, _, h => by cases h; rfl
  | r :: rs, ms, rest, h => by
      cases ms with
      | nil => cases h
      | cons s ms' =>
          cases s with
          | letVar x e =>
              cases e with
              | literal k =>
                  cases k with
                  | zero =>
                      simp only [chkPreRets] at h
                      split at h
                      · rename_i he; simp only [beq_iff_eq] at he; subst he
                        simp only [preRetStmts, List.map_cons, List.cons_append]
                        exact congrArg _ (chkPreRets_eq h)
                      · cases h
                  | succ _ => cases h
              | _ => cases h
          | _ => cases h

/-- Initial local links at the mid point: parameters plus any `preRets` named returns. -/
def preRetLinks (c : DFnCertA) : List LocalLink :=
  c.params ++ c.preRets.map fun r => ⟨r, r, 1, false⟩

/-- Check a non-void post-modifier body (named-return fall-through or captured `returnValues`). -/
def chkPostRetA (st : DStatic) (c : DFnCertA) (cfn : FunctionDef) (ms : List MStmt)
    (es : List MExpr) (post : SolidCore.Solidity.Source.Stmt) : Bool :=
  let S0 := { namedScope (preRetLinks c) cfn.returns with smallArr := c.assume.smallArraySlots }
  let specs := c.rets.map retSpec
  match c.retBody with
  | none =>
      match chkStmt { st with checked := true } c.assume S0 (.entry specs) c.body ms post with
      | none => false
      | some o => !o.rv && (declsOf post).isEmpty &&
          (!o.ft || namedLinksB o.S cfn.returns es specs)
  | some (prefC, n1, retCs) =>
      match CV.captureReturn? post with
      | some (ts, .block ss) =>
          match ss.getLast? >>= CV.returnValues? with
          | some ces =>
              match chkList { st with checked := true } c.assume S0 (.callee []) prefC
                  (ms.take n1) ss.dropLast with
              | some o1 =>
                  match chkArgs { st with checked := true } c.assume o1.S retCs
                      (ms.drop n1) es ces with
                  | some bs =>
                      ts == cfn.returns.map (·.name) && o1.ft && !o1.rv &&
                      decide (n1 ≤ ms.length) &&
                      cfn.returns.all (fun b => !isFixedBytesTy b.ty &&
                        o1.S.envs.contains (b.name, .lit 0) &&
                        !(declsOfList ss.dropLast).contains b.name) &&
                      c.rets.all (fun ty => (retSpec ty).2 == 0) &&
                      widthsLeB bs (c.rets.map fun ty => (retSpec ty).1) &&
                      (c.rets.map fun ty => (retSpec ty).1).all (fun b => decide (b ≤ 256)) &&
                      ces.all (fun ce => match CV.var? ce with
                        | some x => o1.S.holdsWord x | none => true)
                  | none => false
              | none => false
          | none => false
      | _ => false

/-- Common checks shared by void and non-void `restricted` entry points. -/
def chkFnABase (c : DFnCertA) (cfn : FunctionDef) (cls : List SolidCore.Solidity.Source.Stmt)
    (nMS nMD nCheck : String) : Bool :=
  nMS == c.nMS && nMD == c.nMD && nCheck == c.nCheck &&
  cls.all (cleanOKB c.params) && paramsOKA c.params cfn.params && !cfn.payable &&
  guardsOKB (some c.guards) c.params && c.assume.imms.isEmpty && !c.assume.cleanBoolSlots &&
  c.params.all (fun l => l.c != "_sol_hoist_0" && l.c != "_sol_hoist_1" && !isOzModTemp l.m)

/-- **The `restricted` entry checker** (void and non-void). -/
def chkFnA (st : DStatic) (c : DFnCertA) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue (some c.guards) true body, ozModBody? cfn.body with
  | some rest, some (cls, (nMS, nMD, nCheck), post) =>
      chkFnABase c cfn cls nMS nMD nCheck &&
      if c.rets.isEmpty then
        c.preRets.isEmpty && c.retBody.isNone && cfn.returns.isEmpty &&
        decide ((cfn.params.map (·.name)).Nodup) &&
        decide (c.slLen < rest.length) && (rest.getLast?.map MSV.isStop == some true) &&
        ((chkStmt { st with checked := true } c.assume
          { locals := c.params, smallArr := c.assume.smallArraySlots } (.entry []) c.body
          ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) == some false
      else
        match chkPreRets c.preRets rest with
        | none => false
        | some rest1 =>
            match rest1.getLast? >>= MSV.returnValues? with
            | none => false
            | some es =>
                decide (c.slLen < rest1.length) &&
                retsOKB cfn.returns c.rets &&
                decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
                cfn.returns.all (fun b => !b.isStorageRef && b.name != "_sol_hoist_0" &&
                  b.name != "_sol_hoist_1" && !isOzModTemp b.name) &&
                c.preRets.all (fun r => cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty)) &&
                c.params.all (fun l => !c.preRets.contains l.m) &&
                chkPostRetA st c cfn ((rest1.drop c.slLen).dropLast) es post
  | _, _ => false

end VeritySolidCore.Direct.Bytes
