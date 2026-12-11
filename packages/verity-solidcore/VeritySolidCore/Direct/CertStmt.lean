import VeritySolidCore.Direct.CertExprSound
import VeritySolidCore.Direct.SubTable
import VeritySolidCore.Direct.ScopeOps
import VeritySolidCore.Direct.ControlRules
import VeritySolidCore.Direct.CompoundRules
import VeritySolidCore.Direct.CallRules2
import VeritySolidCore.Direct.PackedStore
import VeritySolidCore.Direct.ExitRules
import VeritySolidCore.Direct.UncheckedRules
import VeritySolidCore.Direct.CallRules3
import VeritySolidCore.Direct.IteMerge
import VeritySolidCore.Direct.CaptureRules
import VeritySolidCore.Direct.PtrArgRules
import VeritySolidCore.Direct.Round5Rules
import VeritySolidCore.Direct.Round6Rules
import VeritySolidCore.Direct.KeccakEncodeRules
import VeritySolidCore.Direct.EnumReadRule
import VeritySolidCore.Direct.Round9Rules
import VeritySolidCore.Direct.ArrayRules3
import VeritySolidCore.Direct.ArrayCallRules

/-!
# Direct certificates: statements and statement lists

`chkStmt` / `chkList` check a model statement slice against one SolidCore statement / a
SolidCore list, in a scope and a mode, and return the flags "may fall through", "may return
to the caller" and the scope after the statement; `chkStmt_sound` / `chkList_sound` prove
`StmtOK` / `StmtListOK`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

mutual
/-- Statement certificates (one SolidCore statement). -/
inductive StC where
  | skip
  | block (l : LC)
  /-- SolidCore's re-cleanup of the linked parameter `S.locals[i]` -/
  | selfCleanup (i : Nat)
  /-- SolidCore's re-cleanup of the environment-word local `S.envs[i]` -/
  | selfCleanupEnv (i : Nat)
  | require (c : ECert)
  | ifElse (c : ECert) (t e : StC)
  | ifElseNot (c : ECert) (t e : StC)
  | ret1 (c : ECert)
  | setStorage (c : ECert)
  /-- `T x;` -/
  | declNone
  /-- `T x = e;`, the model binding a fresh name (`letVar`) -/
  | declBind (c : ECert)
  /-- `bytes32 x = bytes32(ce);`, binding a `bytes32`-tagged local -/
  | declBindFB32 (c : ECert)
  /-- `T x = e;`, `e` an alias of the model binding read by `me` -/
  | declAlias (me : MExpr) (c : ECert)
  /-- `T x = e;`, `e` an environment word -/
  | declEnv (w : EnvW) (c : ECert)
  /-- `x = e;`, the model binding or rebinding a name -/
  | assignBind (c : ECert)
  /-- `x = y;` between SolidCore locals, no model statement -/
  | assignAlias
  /-- a call to a void callee, with the callee's parameter sources and body certificate -/
  | callVoid (srcs : List ArgSrc) (body : StC)
  /-- a call returning one word, held by the model binding `m` (width `bits`) -/
  | callOne (m : String) (bits : Nat) (srcs : List ArgSrc) (body : StC)
  /-- `return e;` inside a callee -/
  | retCallee (c : ECert)
  /-- `return;` inside a void callee -/
  | retVoid
  /-- `return x;` of a local (entry function) -/
  | ret1Var (c : ECert)
  /-- `return x;` of a local inside a callee -/
  | retCalleeVar (c : ECert)
  /-- `revert E(args)`, the model's `requireError(0, E, args)` -/
  | revertCustom
  /-- `$.path = v` (whole word): value prelude length, value, slot -/
  | storePath (pv : Nat) (cv : ECert) (sc : SCert)
  /-- `$.path += v` (whole word): value prelude length, value, first slot prelude length, the
      two slots, the key aliases for the second slot (with their positions) -/
  | compoundAdd (pv : Nat) (cv : ECert) (n1 : Nat) (s1 s2 : SCert) (ks : List (LocalLink × Nat))
      (cs : List (String × EnvW))
  /-- `T storage x;` -/
  | aliasDecl
  /-- `T storage x = y;`, `y` the pointer `S.ptrs[pi]` -/
  | aliasFrom (pi : Nat)
  /-- `r = h[i₁]…;` for a pointer local `r`, the slot bound to the model's `m` -/
  | aliasAssignPath (m : String) (sc : SCert)
  /-- `T storage x = h[i₁]…;`, the slot bound to the model's `m` -/
  | aliasFromPath (m : String) (sc : SCert)
  /-- `return;` of a pointer-returning callee, its named return the pointer `S.ptrs[pi]` -/
  | retPtr (pi : Nat)
  /-- a call returning a storage pointer (slot bound to `m`, layout `lay`) -/
  | callPtr (m : String) (lay : StorageLayout) (srcs : List ArgSrc) (body : StC)
  /-- `$.path = v` for a packed lane: value prelude length, value, slot -/
  | storePacked (pv : Nat) (cv : ECert) (sc : SCert)
  /-- `$.slot := C` for a pointer local, the model binding `m := C` -/
  | aliasAssignSlot
  /-- a call returning an environment word (`msg.sender`, `address(this)`, a constant) -/
  | callEnv (w : EnvW) (bits : Nat) (srcs : List ArgSrc) (body : StC)
  /-- `emit E(args)`: each argument's prelude length and certificate -/
  | emit (as : List (Nat × ECert))
  /-- `revert()` -/
  | revertEmpty
  /-- `revert("msg")`, the model's `require(0, msg)` -/
  | revertString
  /-- `require(c, "msg")` -/
  | requireString (c : ECert)
  /-- `assert(c)` -/
  | assert (c : ECert)
  /-- `unchecked { body }`: the body in unchecked mode -/
  | unchecked (body : StC)
  /-- a call to a callee with a named word return, which may fall through: the model binding
      `m` holds the returned word (width `bits`) -/
  | callNamed (m : String) (bits : Nat) (srcs : List ArgSrc) (body : StC)
  /-- `captureReturn [r] (block [return k])` of a literal word: `r` then holds `k` -/
  | captureLit
  /-- `captureReturn [r] (block [return k])` into a `bytesN` named return `r` -/
  | captureLitFB
  /-- `return w` of a literal `bytesN` word against a left-aligned model expression -/
  | ret1FB (c : ECert)
  /-- `return (e₁, …, eₖ)` of multiple word-typed values (entry function) -/
  | retMany (as : List (Nat × ECert))
  /-- `ifElse c t e` (both branches exit) against `pc ++ ds ++ ite c mt me :: post` -/
  | itePost (n nd : Nat) (c : ECert) (t e : StC)
  /-- `T storage x = h[k];`, `h` the struct pointer `S.ptrs[pi]`, `k` a member: no model
      statement -/
  | aliasMember (pi : Nat)
  /-- `revert E(args)` with a model prelude for the error arguments -/
  | revertCustomArgs (as : List (Nat × ECert))
  /-- `require(c, E(args))` with a model prelude for the condition and error arguments -/
  | requireCustomArgs (nc : Nat) (c : ECert) (as : List (Nat × ECert))
  /-- `return (e₁, …, eₖ)` inside a callee -/
  | retCalleeMany (as : List (Nat × ECert))
  /-- a call returning two values (words or `bool`s), held by `m1` (`k1`) and `m2` (`k2`) -/
  | callTwo (m1 m2 : String) (k1 k2 : Nat) (srcs : List ArgSrc) (body : StC)
  /-- `captureReturn [] body` for a non-returning body (e.g. an inlined modifier block) -/
  | captureVoid (body : StC)
  /-- `T storage x = h[i₁]…[iₖ][ord];` with trailing struct-member word offset `off` -/
  | aliasFromPathOff (m : String) (sc : SCert)
  /-- unchecked `$.path += v` / `$.path -= v` (`isSub`) on a whole-word `uint256` member -/
  | compoundWrap (isSub : Bool) (pv : Nat) (c : ECert) (n1 : Nat) (s1 s2 : SCert)
      (ks : List (LocalLink × Nat)) (ecs : List (String × EnvW))
  /-- `x = y;` copying a `bytes32`-tagged local `S.locals[i]` into a `bytes32` local -/
  | assignAliasFB32 (i : Nat)
  /-- `bytes32 x = y;` copying a `bytes32`-tagged local `S.locals[i]` into a fresh local -/
  | declAliasFB32 (i : Nat)
  /-- `t = g(args)` where `g` is a pure `keccak256(abi.encode(…))` helper returning `bytes32` -/
  | callKeccakEncode (pv qv hv : String) (srcs : List ArgSrc)
  /-- `return ptr.enumField;` for a packed 1-byte `enum` lane with `Panic(0x21)` bounds check -/
  | ret1Enum (raw t1 t2 t3 : String) (o maxVal : Nat) (sc : SCert)
  /-- `$.path = v` for a scalar `bool` slot under `CleanBoolSlots` (`A.cleanBoolSlots = true`) -/
  | storeBoolClean (pv : Nat) (cv : ECert) (sc : SCert)
  /-- `uint256 x = ++$.path;` pre-increment on a whole-word `uint256` slot -/
  | declIncDecSlot (sc : SCert)
  /-- `delete $.path;` on a whole-word scalar slot -/
  | deletePath (sc : SCert)
  /-- `arr.push(v);` on a `bytes32[]` dynamic storage array -/
  | arrayPushFB32 (sc : SCert) (li : Nat) (castFB32 : Bool)
  /-- `arr.pop();` on a `bytes32[]` dynamic storage array -/
  | arrayPopFB32 (sc : SCert)
  /-- `bytes32 x = arr[i];` on a `bytes32[]` dynamic storage array -/
  | declArrayElemFB32 (sc : SCert) (li : Nat)
  /-- `arr[i] = v;` on a `bytes32[]` dynamic storage array -/
  | storeArrayElemFB32 (sc : SCert) (li lv : Nat)
/-- List certificates (a SolidCore statement list). -/
inductive LC where
  | nil
  /-- the head SolidCore statement against the first `n` model statements -/
  | cons (n : Nat) (h : StC) (t : LC)
  /-- the head SolidCore statement exits; the rest is dead -/
  | exit (h : StC)
  /-- a getter prelude binding the root constant `raw` -/
  | getter (raw : String) (rest : LC)
  /-- a model `let` of the value of the linked SolidCore local `x`, no SolidCore statement -/
  | mlet (x : String) (c : ECert) (rest : LC)
  /-- a dead model `let` of a fresh temporary (a literal or a binding read) -/
  | dlet (rest : LC)
  /-- `ifElse c t skip` against the model's `pc ++ ds ++ ite c mt me :: post` (`n = |pc|`,
      `nd = |ds|`): `t` against `mt.take k`, the rest against `me ++ post` -/
  | iteMerge (n nd : Nat) (c : ECert) (k : Nat) (t : StC) (rest : LC)
  /-- `bool h2 = h0; if ((!)? h2) ct; rest` against `letVar r m0; ite m0 mt me; post` -/
  | iteHoist (neg : Bool) (i : Nat) (body : StC) (rest : LC)
  /-- dead `ite (lt (localVar m) (literal k)) [] [panicCode 33]` where `2 ^ bits ≤ k < 2 ^ 256` -/
  | deadGuard (i : Nat) (rest : LC)
  /-- Hoisted `!g(p, v)` branch (`EnumerableSet._add`): `bool h = g(p, v); if (!h) ct else ce` -/
  | iteNotCallEq0 (pi li : Nat) (ec : ECert) (t e : StC)
end

deriving instance Repr for StC, LC

/-- `Mode.retFree`, as a Bool. -/
def Mode.retFreeB : Mode → List String → Bool
  | .calleePtr r _ _, D => !D.contains r
  | _, _ => true

theorem Mode.retFree_of {md : Mode} {D : List String} (h : md.retFreeB D = true) :
    md.retFree D := by
  cases md <;> simp_all [Mode.retFreeB, Mode.retFree]

/-- What the checker returns for a statement: may fall through, may return to the caller,
    the scope after it. -/
structure SOut where
  ft : Bool
  rv : Bool
  S : DScope

/-! ## SolidCore statement views for the getter -/

namespace CV

def storageAlias? : CStmt → Option (String × String)
  | .storageAlias a b => some (a, b) | _ => none
def captureReturn? : CStmt → Option (List String × CStmt)
  | .captureReturn ts s => some (ts, s) | _ => none
def internalCall? : CStmt → Option (List String × String × List CExpr)
  | .internalCall ts g as => some (ts, g, as) | _ => none
def storageAliasFrom? : CStmt → Option (String × String)
  | .storageAliasFrom a b => some (a, b) | _ => none
def deleteIndex? : CStmt → Option (LValue × CExpr)
  | .deleteValue (.index lb i) => some (lb, i) | _ => none
def arrayPushRef0? : CStmt → Option (String × CExpr)
  | .storageArrayPushRefPath b [.word 0] (some a) => some (b, a) | _ => none
def arrayPopRef0? : CStmt → Option String
  | .storageArrayPopRefPath b [.word 0] => some b | _ => none
def indexVar? : Option CExpr → Option (CExpr × String)
  | some (.index cp (.var ci)) => some (cp, ci) | _ => none
def assignIndexVar? : CStmt → Option (LValue × String × String)
  | .assign (.index lb (.var ci)) (.var y) => some (lb, ci, y) | _ => none

theorem deleteIndex?_eq {cs : CStmt} {lb : LValue} {i : CExpr}
    (h : deleteIndex? cs = some (lb, i)) : cs = .deleteValue (.index lb i) := by
  unfold deleteIndex? at h; split at h <;> cases h; rfl
theorem arrayPushRef0?_eq {cs : CStmt} {b : String} {a : CExpr}
    (h : arrayPushRef0? cs = some (b, a)) : cs = .storageArrayPushRefPath b [.word 0] (some a) := by
  unfold arrayPushRef0? at h; split at h <;> cases h; rfl
theorem arrayPopRef0?_eq {cs : CStmt} {b : String}
    (h : arrayPopRef0? cs = some b) : cs = .storageArrayPopRefPath b [.word 0] := by
  unfold arrayPopRef0? at h; split at h <;> cases h; rfl
theorem indexVar?_eq {oe : Option CExpr} {cp : CExpr} {ci : String}
    (h : indexVar? oe = some (cp, ci)) : oe = some (.index cp (.var ci)) := by
  unfold indexVar? at h; split at h <;> cases h; rfl
theorem assignIndexVar?_eq {cs : CStmt} {lb : LValue} {ci y : String}
    (h : assignIndexVar? cs = some (lb, ci, y)) : cs = .assign (.index lb (.var ci)) (.var y) := by
  unfold assignIndexVar? at h; split at h <;> cases h; rfl

def iteNotCallStmts? : List CStmt →
    Option (String × String × String × String × String × String × String × CStmt × CStmt)
  | [.varDecl .bool h none,
     .block [.storageAliasFrom a0 pC,
             .varDecl (.fixedBytes 32) a1 (some (.var vC)),
             .varDecl .bool r none,
             .captureReturn [r'] (.internalCall [r''] g [.var a0', .var a1']),
             .assign (.var h') (.var r''')],
     .ifElse (.unary .logicalNot (.var h'')) ct ce] =>
    if r' == r && r'' == r && r''' == r && a0' == a0 && a1' == a1 && h' == h && h'' == h then
      some (h, a0, pC, a1, vC, r, g, ct, ce)
    else none
  | _ => none

def neZeroRetBody? : CStmt → Option CExpr
  | .block [.skip, .skip, .skip, .block [.returnValues [.binary .ne ce0 (.word 0)]]] => some ce0
  | _ => none

def iteNotCallModel? (ms : List MStmt) :
    Option (List MStmt × String × MExpr × Option String × List MStmt × List MStmt) :=
  match ms.reverse with
  | .ite (.localVar c) mt me :: .letVar c' (.logicalNot (.logicalNot (.eq e (.literal 0)))) :: preR =>
      if c' == c then some (preR.reverse, c, e, none, mt, me) else none
  | .ite (.localVar c) mt me :: .letVar z (.literal 0) ::
      .letVar c' (.logicalNot (.logicalNot (.eq e (.literal 0)))) :: preR =>
      if c' == c then some (preR.reverse, c, e, some z, mt, me) else none
  | _ => none

def pair? {α : Type} : List α → Option (α × α) | [a, b] => some (a, b) | _ => none
def single? {α : Type} : List α → Option α | [a] => some a | _ => none
def isCalleeMode : Mode → Bool | .callee _ => true | _ => false
def isFB32Ty : Ty → Bool | .fixedBytes 32 => true | _ => false
def isBoolTy : Ty → Bool | .bool => true | _ => false
def deadOkB (mnames : List String) (c : String) : Option String → Bool
  | none => true | some z => !(mnames.contains z) && z != c
theorem isFB32Ty_eq {t : Ty} (h : isFB32Ty t = true) : t = .fixedBytes 32 := by
  unfold isFB32Ty at h; split at h <;> cases h; rfl
theorem isBoolTy_eq {t : Ty} (h : isBoolTy t = true) : t = .bool := by
  unfold isBoolTy at h; split at h <;> cases h; rfl

theorem iteNotCallStmts?_eq {ss h a0 pC a1 vC r g ct ce}
    (hs : iteNotCallStmts? ss = some (h, a0, pC, a1, vC, r, g, ct, ce)) :
    ss = iteNotCallStmts h a0 pC a1 vC r g ct ce := by
  unfold iteNotCallStmts? at hs; split at hs <;> simp_all [iteNotCallStmts]
theorem neZeroRetBody?_eq {s ce0} (hs : neZeroRetBody? s = some ce0) : s = neZeroRetBody ce0 := by
  unfold neZeroRetBody? at hs; split at hs <;> cases hs; rfl
theorem iteNotCallModel?_eq {ms pre c e dead mt me}
    (hs : iteNotCallModel? ms = some (pre, c, e, dead, mt, me)) :
    ms = pre ++ [.letVar c (.logicalNot (.logicalNot (.eq e (.literal 0))))] ++
      deadInitStmts dead ++ [.ite (.localVar c) mt me] := by
  unfold iteNotCallModel? at hs
  cases hrev : ms.reverse with
  | nil => simp [hrev] at hs
  | cons a rest =>
    rw [hrev] at hs
    have hms := congrArg List.reverse hrev; simp only [List.reverse_reverse] at hms
    split at hs <;> (cases dead <;> simp_all [deadInitStmts, List.reverse_cons])
theorem pair?_eq {α : Type} {xs : List α} {a b : α} (h : pair? xs = some (a, b)) : xs = [a, b] := by
  unfold pair? at h; split at h <;> cases h; rfl
theorem single?_eq {α : Type} {xs : List α} {a : α} (h : single? xs = some a) : xs = [a] := by
  unfold single? at h; split at h <;> cases h; rfl
def storageAliasAssignSlot? : CStmt → Option (String × Nat × StorageLayout)
  | .storageAliasAssignSlot n w l => some (n, w, l) | _ => none

def aliasAssignPath? : CStmt → Option (String × String × List CExpr)
  | .storageAliasAssignFromPath r h is => some (r, h, is) | _ => none

theorem aliasAssignPath?_eq {s : CStmt} {r h : String} {is : List CExpr}
    (e : aliasAssignPath? s = some (r, h, is)) : s = .storageAliasAssignFromPath r h is := by
  unfold aliasAssignPath? at e; split at e <;> simp_all

def aliasFromPath? : CStmt → Option (String × String × List CExpr)
  | .storageAliasFromPath x h is => some (x, h, is) | _ => none

theorem aliasFromPath?_eq {s : CStmt} {x h : String} {is : List CExpr}
    (e : aliasFromPath? s = some (x, h, is)) : s = .storageAliasFromPath x h is := by
  unfold aliasFromPath? at e; split at e <;> simp_all

def unchecked? : CStmt → Option CStmt
  | .unchecked s => some s | _ => none

theorem unchecked?_eq {s b : CStmt} (h : unchecked? s = some b) : s = .unchecked b := by
  unfold unchecked? at h; split at h <;> simp_all

def revert? : CStmt → Option (String × List CExpr)
  | .revert n as => some (n, as) | _ => none

theorem revert?_eq {s : CStmt} {n : String} {as : List CExpr} (h : revert? s = some (n, as)) :
    s = .revert n as := by unfold revert? at h; split at h <;> simp_all

def assignIndex? : CStmt → Option (LValue × CExpr × CExpr)
  | .assign (.index lb i) e => some (lb, i, e) | _ => none

theorem assignIndex?_eq {s : CStmt} {lb : LValue} {i e : CExpr}
    (h : assignIndex? s = some (lb, i, e)) : s = .assign (.index lb i) e := by
  unfold assignIndex? at h; split at h <;> simp_all

def compoundAdd? : CStmt → Option (CExpr × CExpr)
  | .exprStmt (.assignment (some .add) (some (ValueCleanup.uint 256)) t e) => some (t, e)
  | _ => none

theorem compoundAdd?_eq {s : CStmt} {t e : CExpr} (h : compoundAdd? s = some (t, e)) :
    s = VeritySolidCore.Core.compoundAdd t e := by
  unfold compoundAdd? at h; split at h <;> simp_all [VeritySolidCore.Core.compoundAdd]

def compoundWrap? : CStmt → Option (Bool × CExpr × CExpr)
  | .exprStmt (.assignment (some .add) (some (ValueCleanup.uint 256)) t e) => some (false, t, e)
  | .exprStmt (.assignment (some .sub) (some (ValueCleanup.uint 256)) t e) => some (true, t, e)
  | _ => none

theorem compoundWrap?_eq {s : CStmt} {isSub : Bool} {t e : CExpr}
    (h : compoundWrap? s = some (isSub, t, e)) : s = compoundWrap isSub t e := by
  unfold compoundWrap? at h; split at h <;> simp_all [compoundWrap]

def varDecl? : CStmt → Option (Ty × String × Option CExpr)
  | .varDecl ty x e => some (ty, x, e) | _ => none

def castFB32? : CExpr → Option CExpr
  | .castOp (.fixedBytes 32) 32 e => some e | _ => none

theorem castFB32?_eq {ce e : CExpr} (h : castFB32? ce = some e) :
    ce = .castOp (.fixedBytes 32) 32 e := by
  unfold castFB32? at h; split at h <;> simp_all

theorem varDecl?_eq {s : CStmt} {ty : Ty} {x : String} {e : Option CExpr}
    (h : varDecl? s = some (ty, x, e)) : s = .varDecl ty x e := by
  unfold varDecl? at h; split at h <;> simp_all

theorem storageAlias?_eq {s : CStmt} {a b : String} (h : storageAlias? s = some (a, b)) :
    s = .storageAlias a b := by unfold storageAlias? at h; split at h <;> simp_all
theorem captureReturn?_eq {s : CStmt} {ts : List String} {s' : CStmt}
    (h : captureReturn? s = some (ts, s')) : s = .captureReturn ts s' := by
  unfold captureReturn? at h; split at h <;> simp_all
theorem internalCall?_eq {s : CStmt} {ts : List String} {g : String} {as : List CExpr}
    (h : internalCall? s = some (ts, g, as)) : s = .internalCall ts g as := by
  unfold internalCall? at h; split at h <;> simp_all
theorem storageAliasFrom?_eq {s : CStmt} {a b : String} (h : storageAliasFrom? s = some (a, b)) :
    s = .storageAliasFrom a b := by unfold storageAliasFrom? at h; split at h <;> simp_all
theorem storageAliasAssignSlot?_eq {s : CStmt} {n : String} {w : Nat} {l : StorageLayout}
    (h : storageAliasAssignSlot? s = some (n, w, l)) : s = .storageAliasAssignSlot n w l := by
  unfold storageAliasAssignSlot? at h; split at h <;> simp_all

end CV

/-- The getter prelude's three SolidCore statements, read backwards: getter, `r`, `h`. -/
def unGetterPrelude (ss : List CStmt) : Option (String × String × String × List CStmt) :=
  match ss with
  | s1 :: s2 :: s3 :: rest => do
      let (r, tgt) ← CV.storageAlias? s1
      let (ts, inner) ← CV.captureReturn? s2
      let (ts', g, as) ← CV.internalCall? inner
      let (h, r') ← CV.storageAliasFrom? s3
      ensure (tgt == uninitializedStorageReturnTarget && ts == [r] && ts' == [r] && as.isEmpty &&
        r' == r)
      some (g, r, h, rest)
  | _ => none

/-- An ERC-7201 getter: its constant slot and layout. -/
def getterShape (G : InternalFunction) : Option (Nat × StorageLayout) :=
  match G.returns with
  | [b] => do
      let ss ← CV.block? G.body
      match ss with
      | [s1, s2] => do
          let inner ← CV.block? s2
          match inner with
          | [s3] => do
              let (n, w, lay) ← CV.storageAliasAssignSlot? s3
              ensure (G.params.isEmpty && b.isStorageRef && CV.isSkip s1 && n == b.name)
              some (w, lay)
          | _ => none
      | _ => none
  | _ => none

/-- Model arguments that are linked atoms or literal words, with their widths. -/
def argLinks (S : DScope) : List MExpr → List CExpr → Option (List Nat)
  | [], [] => some []
  | e :: es, ce :: ces => do
      let bs ← argLinks S es ces
      match MV.lit? e, CV.word? ce with
      | some k, some k' => if k == k' && decide (k < 2 ^ 256) then some (256 :: bs) else none
      | _, _ => do
          let l ← S.locals.find? (fun l => !l.fb32 && MV.read? e == some l.m && CV.var? ce == some l.c)
          some (l.bits :: bs)
  | _, _ => none

/-- Every argument is a SolidCore local. -/
def argVars : List CExpr → Option (List String)
  | [] => some []
  | e :: es => do
      let x ← CV.var? e
      let xs ← argVars es
      some (x :: xs)

theorem argVars_eq : ∀ {es : List CExpr} {xs : List String}, argVars es = some xs →
    es = xs.map Expr.var
  | [], xs, h => by simp only [argVars, Option.some.injEq] at h; subst h; rfl
  | e :: es, xs, h => by
      simp only [argVars, obind_eq_some] at h
      obtain ⟨x, hx, xs', hxs, hr⟩ := h
      cases hr
      rw [CV.var?_eq hx, argVars_eq hxs]; rfl

/-- `ArgsLinked`, as a Bool. -/
def argsLinkedB (S : DScope) : List String → List ArgSrc → Bool
  | [], [] => true
  | a :: as, .loc l :: ss => S.locals.contains l && l.c == a && argsLinkedB S as ss
  | a :: as, .env w :: ss => S.envs.contains (a, w) && w.ok && argsLinkedB S as ss
  | a :: as, .ptr p :: ss => S.ptrs.any (ptrEq p) && p.c == a && argsLinkedB S as ss
  | _, _ => false

theorem argsLinkedB_sound {S : DScope} : ∀ {as : List String} {srcs : List ArgSrc},
    argsLinkedB S as srcs = true → ArgsLinked S as srcs
  | [], [], _ => trivial
  | a :: as, .loc l :: ss, h => by
      simp only [argsLinkedB, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨List.contains_iff_mem.mp h.1.1, h.1.2, argsLinkedB_sound h.2⟩
  | a :: as, .env w :: ss, h => by
      simp only [argsLinkedB, Bool.and_eq_true] at h
      exact ⟨List.contains_iff_mem.mp h.1.1, h.1.2, argsLinkedB_sound h.2⟩
  | a :: as, .ptr p :: ss, h => by
      simp only [argsLinkedB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, he⟩ := List.any_eq_true.mp h.1.1
      exact ⟨by rw [ptrEq_sound he]; exact hq, h.1.2, argsLinkedB_sound h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [argsLinkedB] at h

/-- SolidCore word parameter types, as a Bool. -/
def wordDeclsB : List BindingDecl → Bool
  | [] => true
  | b :: bs => isWordTyC b.ty && wordDeclsB bs

theorem isWordTyC_cases {ty : Ty} (h : isWordTyC ty = true) : ty = Ty.uint256 ∨ ty = Ty.address := by
  cases ty <;> simp_all [isWordTyC]

theorem wordDeclsB_sound : ∀ {bs : List BindingDecl}, wordDeclsB bs = true → WordDecls bs
  | [], _ => trivial
  | b :: bs, h => by
      simp only [wordDeclsB, Bool.and_eq_true] at h
      exact ⟨isWordTyC_cases h.1, wordDeclsB_sound h.2⟩

/-- Word types, as a Bool. -/
def wordTysB : List Ty → Bool
  | [] => true
  | t :: ts => isWordTyC t && wordTysB ts

theorem wordTysB_sound : ∀ {ts : List Ty}, wordTysB ts = true → WordTys ts
  | [], _ => trivial
  | t :: ts, h => by
      simp only [wordTysB, Bool.and_eq_true] at h
      exact ⟨isWordTyC_cases h.1, wordTysB_sound h.2⟩

/-- The single element of a list. -/
def single1? {α : Type} : List α → Option α
  | [a] => some a
  | _ => none

theorem single1?_eq {α : Type} {l : List α} {a : α} (h : single1? l = some a) : l = [a] := by
  unfold single1? at h; split at h <;> simp_all

/-- The model's single statement of a slice. -/
def single? : List MStmt → Option MStmt
  | [s] => some s
  | _ => none

theorem single?_eq {ms : List MStmt} {s : MStmt} (h : single? ms = some s) : ms = [s] := by
  unfold single? at h; split at h <;> simp_all

/-- A whole-word `uint256` layout. -/
def isScalarLay : StorageLayout → Bool
  | .scalar .uint256 => true
  | .packedScalar 0 32 false .uint256 => true
  | _ => false

theorem isScalarLay_eq {l : StorageLayout} (h : isScalarLay l = true) : WholeWord l := by
  unfold isScalarLay at h; split at h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · cases h

/-- The model's read-and-add tail read backwards: raw field, `o`, `t`, slot, value. -/
def unReadAddTail (ms : List MStmt) : Option (String × String × String × MExpr × MExpr) :=
  match ms with
  | [s1, s2, s3] => do
      let (o, rd) ← MSV.letVar? s1
      let (raw, es) ← MV.rawRead? rd
      let (t, _) ← MSV.letVar? s2
      let (el, ev) ← unCheckedAddTail t [s2, s3]
      ensure (MV.lvar? el == some o)
      some (raw, o, t, es, ev)
  | _ => none

theorem unReadAddTail_eq {ms : List MStmt} {raw o t : String} {es ev : MExpr}
    (h : unReadAddTail ms = some (raw, o, t, es, ev)) : ms = readAddTail raw o t es ev := by
  unfold unReadAddTail at h
  split at h
  · simp only [obind_eq_some] at h
    obtain ⟨⟨o', rd⟩, h1, ⟨raw', es'⟩, h2, ⟨t', z⟩, h3, ⟨el, ev'⟩, h4, u, h5, h6⟩ := h
    cases h6
    dsimp only at *
    have h5' := ensure_eq h5
    simp only [beq_iff_eq] at h5'
    have h4' := unCheckedAddTail_eq h4
    simp only [checkedAddTail, List.cons.injEq] at h4'
    rw [MSV.letVar?_eq h1, MV.rawRead?_eq h2, h4'.1, h4'.2.1, MV.lvar?_eq h5']
    rfl
  · cases h

/-- `AliasesAfter` for one key, at a given position, as a Bool. -/
def aliasOKB (S : DScope) (L : List MStmt) (k : LocalLink) (j : Nat) : Bool :=
  match L[j]? with
  | some s => match MSV.letVar? s with
      | some (m, e0) => match S.locals.find? (·.c == k.c) with
          | some l => m == k.m && MV.read? e0 == some l.m && k.bits == l.bits &&
              k.fb32 == l.fb32 && !(asgL L).contains l.m &&
              !(asgL (L.drop (j + 1))).contains k.m
          | none => false
      | none => false
  | none => false

/-- `EnvAliases` for one temporary, as a Bool. -/
def envAliasOKB (L : List MStmt) (c : String × EnvW) : Bool :=
  match L.head? >>= MSV.letVar? with
  | some (k, e) => k == c.1 && envMatch e c.2 && c.2.ok &&
      !(asgL L.tail).contains c.1
  | none => false

def isBoolTy : Ty → Bool
  | .bool => true
  | _ => false

theorem isBoolTy_eq {ty : Ty} (h : isBoolTy ty = true) : ty = .bool := by
  cases ty <;> simp_all [isBoolTy]

def isFB32Ty : Ty → Bool | .fixedBytes 32 => true | _ => false

theorem isFB32Ty_eq {ty : Ty} (h : isFB32Ty ty = true) : ty = .fixedBytes 32 := by
  cases ty <;> try simp [isFB32Ty] at h
  split at h
  · assumption
  · cases h

/-- `ParamSrcs`, as a Bool. -/
def paramSrcsB : List BindingDecl → List ArgSrc → Bool
  | [], [] => true
  | _ :: ps, .ptr _ :: ss => paramSrcsB ps ss
  | p :: ps, .loc l :: ss =>
      (if l.fb32 then isFB32Ty p.ty && decide (l.bits ≤ 256)
       else isWordTyC p.ty || (isBoolTy p.ty && (ArgSrc.loc l).boolOK)) && paramSrcsB ps ss
  | p :: ps, .env w :: ss =>
      (isWordTyC p.ty || (isBoolTy p.ty && (ArgSrc.env w).boolOK)) && paramSrcsB ps ss
  | _, _ => false

theorem paramSrcsB_sound : ∀ {ps : List BindingDecl} {ss : List ArgSrc},
    paramSrcsB ps ss = true → ParamSrcs ps ss
  | [], [], _ => trivial
  | p :: ps, .ptr _ :: ss, h => ⟨trivial, paramSrcsB_sound (by simpa [paramSrcsB] using h)⟩
  | p :: ps, .loc l :: ss, h => by
      simp only [paramSrcsB, Bool.and_eq_true] at h
      refine ⟨?_, paramSrcsB_sound h.2⟩
      cases hfb : l.fb32 with
      | true =>
          simp only [hfb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
          exact by simpa [ArgSrc.paramOK, hfb] using ⟨isFB32Ty_eq h.1.1, h.1.2⟩
      | false =>
          simp only [hfb, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h
          simp only [ArgSrc.paramOK, hfb, Bool.false_eq_true, ↓reduceIte]
          rcases h.1 with h1 | ⟨h1, h2⟩
          · exact Or.inl (isWordTyC_cases h1)
          · exact Or.inr ⟨isBoolTy_eq h1, h2⟩
  | p :: ps, .env w :: ss, h => by
      simp only [paramSrcsB, Bool.and_eq_true, Bool.or_eq_true] at h
      refine ⟨?_, paramSrcsB_sound h.2⟩
      rcases h.1 with h1 | ⟨h1, h2⟩
      · exact Or.inl (isWordTyC_cases h1)
      · exact Or.inr ⟨isBoolTy_eq h1, h2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [paramSrcsB] at h

/-- The static conditions of a call (without requiring a checked caller). -/
def callOKAnyB (S : DScope) (G : InternalFunction) (as : List String)
    (srcs : List ArgSrc) (ms : List MStmt) : Bool :=
  paramSrcsB G.params srcs && decide ((G.params.map (·.name)).Nodup) &&
    G.params.length == srcs.length && argsLinkedB S as srcs &&
    S.mnames.all (fun n => !(asgL ms).contains n)

/-- The static conditions of a call, as a Bool. -/
def callOKB (st : DStatic) (S : DScope) (G : InternalFunction) (as : List String)
    (srcs : List ArgSrc) (ms : List MStmt) : Bool :=
  callOKAnyB S G as srcs ms && st.checked

/-- A callee's single return binding. -/
def oneRet? : List BindingDecl → Option BindingDecl
  | [b] => some b
  | _ => none

theorem oneRet?_eq {bs : List BindingDecl} {b : BindingDecl} (h : oneRet? bs = some b) :
    bs = [b] := by
  unfold oneRet? at h; split at h <;> simp_all

/-- A callee with one word return. -/
def oneWordRet (G : InternalFunction) : Bool :=
  match G.returns with
  | [b] => isWordTyC b.ty
  | _ => false

/-- A type that keeps words below `2 ^ bits` unchanged under `coerceValue?`. -/
def coeTyB (ty : Ty) (bits : Nat) : Bool :=
  isWordTyC ty || (match ty with | .bool => decide (bits ≤ 1) | _ => false)

/-- A callee returning one value of a type that keeps words below `2 ^ bits` unchanged. -/
def oneCoeRet (G : InternalFunction) (bits : Nat) : Bool :=
  match G.returns with
  | [b] => coeTyB b.ty bits
  | _ => false

/-- A callee returning two values whose types keep words below `2 ^ k1` / `2 ^ k2` unchanged. -/
def twoCoeRet (G : InternalFunction) (k1 k2 : Nat) : Bool :=
  match G.returns with
  | [b1, b2] => coeTyB b1.ty k1 && coeTyB b2.ty k2
  | _ => false

/-- The SolidCore name a scope links to `y` (a model binding, or an environment word). -/
def aliasOf (S : DScope) (x y : String) : Option DScope :=
  match S.locals.find? (fun l => l.c == y && !l.fb32) with
  | some l => some ((S.dropC x).addLocal ⟨l.m, x, l.bits, false⟩)
  | none => match S.envs.find? (·.1 == y) with
      | some e => some ((S.dropC x).addEnv (x, e.2))
      | none => none

/-- Pointwise `≤` on width lists. -/
def widthsLeB : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && widthsLeB as bs
  | _, _ => false

theorem WordsFit.widen : ∀ {as bs ws : List Nat}, widthsLeB as bs = true → WordsFit as ws →
    WordsFit bs ws
  | [], [], [], _, _ => trivial
  | a :: as, b :: bs, w :: ws, h, ⟨hw, hf⟩ => by
      simp only [widthsLeB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) h.1), hf.widen h.2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [widthsLeB] at h
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim

theorem ExprsOK.widen {X : DCtx} {S : DScope} {pre : List MStmt} {es : List MExpr}
    {ces : List CExpr} {as bs : List Nat} (h : ExprsOK X S pre es ces as)
    (hle : widthsLeB as bs = true) : ExprsOK X S pre es ces bs := by
  intro d0 d rt hR
  obtain ⟨d', hx, hR', ws, hws, hfit, hces⟩ := h d0 d rt hR
  exact ⟨d', hx, hR', ws, hws, hfit.widen hle, hces⟩

/-- Check event arguments: each never reverts, its value survives the later preludes; returns
    the widths. -/
def chkArgs (st : DStatic) (A : DAssume) (S : DScope) :
    List (Nat × ECert) → List MStmt → List MExpr → List CExpr → Option (List Nat)
  | [], ms, [], [] => do
      ensure ms.isEmpty
      some []
  | (n, c) :: as, ms, e :: es, ce :: ces => do
      let (b, nr) ← chkExpr st A S c (ms.take n) e ce
      let bs ← chkArgs st A S as (ms.drop n) es ces
      ensure (nr && exprOnlyEnvAndUnwrittenLocals (asgL (ms.drop n)) e)
      some (b :: bs)
  | _, _, _, _ => none

def mexprEqK : MExpr → MExpr → Bool
  | .mload a, .mload a' => MV.mexprEq a a'
  | .le a b, .le a' b' => MV.mexprEq a a' && MV.mexprEq b b'
  | .ge a b, .ge a' b' => MV.mexprEq a a' && MV.mexprEq b b'
  | .keccak256 a b, .keccak256 a' b' => MV.mexprEq a a' && MV.mexprEq b b'
  | .bitAnd a b, .bitAnd a' b' => mexprEqK a a' && mexprEqK b b'
  | .shr a b, .shr a' b' => mexprEqK a a' && mexprEqK b b'
  | .storageArrayElement r a, .storageArrayElement r' a' => r == r' && mexprEqK a a'
  | a, b => MV.mexprEq a b

theorem mexprEqK_sound {a b : MExpr} (h : mexprEqK a b = true) : a = b := by
  unfold mexprEqK at h
  split at h
  · rw [MV.mexprEq_sound h]
  · simp only [Bool.and_eq_true] at h; rw [MV.mexprEq_sound h.1, MV.mexprEq_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [MV.mexprEq_sound h.1, MV.mexprEq_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [MV.mexprEq_sound h.1, MV.mexprEq_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [mexprEqK_sound h.1, mexprEqK_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [mexprEqK_sound h.1, mexprEqK_sound h.2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, mexprEqK_sound h.2]
  · exact MV.mexprEq_sound h

def mstmtEq : MStmt → MStmt → Bool
  | .letVar x e, .letVar x' e' => x == x' && mexprEqK e e'
  | .mstore a v, .mstore a' v' => mexprEqK a a' && mexprEqK v v'
  | .panicCode e, .panicCode e' => mexprEqK e e'
  | .ite c [] [t], .ite c' [] [t'] => mexprEqK c c' && mstmtEq t t'
  | .returnValues [e], .returnValues [e'] => mexprEqK e e'
  | _, _ => false

def mstmtListEq : List MStmt → List MStmt → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => mstmtEq s s' && mstmtListEq ss ss'
  | _, _ => false

theorem mstmtEq_eq {s s' : MStmt} (h : mstmtEq s s' = true) : s = s' := by
  unfold mstmtEq at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, mexprEqK_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [mexprEqK_sound h.1, mexprEqK_sound h.2]
  · rw [mexprEqK_sound h]
  · simp only [Bool.and_eq_true] at h; rw [mexprEqK_sound h.1, mstmtEq_eq h.2]
  · rw [mexprEqK_sound h]
  · cases h

theorem mstmtListEq_eq : ∀ {ss ss' : List MStmt}, mstmtListEq ss ss' = true → ss = ss'
  | [], [], _ => rfl
  | s :: ss, s' :: ss', h => by
      simp only [mstmtListEq, Bool.and_eq_true] at h
      rw [mstmtEq_eq h.1, mstmtListEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mstmtListEq] at h

mutual
/-- Check one SolidCore statement against a model slice. -/
def chkStmt (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) :
    StC → List MStmt → CStmt → Option SOut
  | .skip, ms, cs => do
      ensure (ms.isEmpty && CV.isSkip cs)
      some ⟨true, false, S⟩
  | .block l, ms, cs => do
      let ss ← CV.block? cs
      let o ← chkList st A S md l ms ss
      ensure (md.retFreeB (declsOfList ss))
      some ⟨o.ft, o.rv, o.S.filterC (declsOfList ss)⟩
  | .selfCleanup i, ms, cs => do
      let l ← S.locals[i]?
      let (lv, e) ← CV.assign? cs
      let (n, x) ← CV.cleanup? e
      ensure (ms.isEmpty && !l.fb32 && (match lv with | .var y => y == l.c | _ => false) &&
        CV.var? x == some l.c && decide (0 < n) && decide (n ≤ 256) && decide (l.bits ≤ n))
      some ⟨true, false, S⟩
  | .selfCleanupEnv i, ms, cs => do
      let (c, w) ← S.envs[i]?
      let (lv, e) ← CV.assign? cs
      let (n, x) ← CV.cleanup? e
      ensure (ms.isEmpty && w.ok && (match lv with | .var y => y == c | _ => false) &&
        CV.var? x == some c && decide (0 < n) && decide (n ≤ 256) && decide (w.bits ≤ n))
      some ⟨true, false, S⟩
  | .require c, ms, cs => do
      let last ← ms.getLast?
      let (ec, name, args) ← MSV.requireError? last
      let (cc, name', cargs) ← CV.requireCustom? cs
      let bits ← argLinks S args cargs
      let (bc, _) ← chkExpr st A S c ms.dropLast ec cc
      ensure (name == name' && A.errors.contains (name, bits) && decide (bc ≤ 256))
      some ⟨true, false, S⟩
  | .ifElse c t e, ms, cs => do
      let last ← ms.getLast?
      let (ec, mt, me) ← MSV.ite? last
      let (cc, ct, ce) ← CV.ifElse? cs
      let (bc, _) ← chkExpr st A S c ms.dropLast ec cc
      let o1 ← chkStmt st A S md t mt ct
      let o2 ← chkStmt st A S md e me ce
      ensure (decide (bc ≤ 256))
      let sa := if !o1.ft && !o1.rv then o2.S.smallArr
        else if !o2.ft && !o2.rv then o1.S.smallArr
        else o1.S.smallArr.filter (o2.S.smallArr.contains ·)
      let Sm := if !o1.ft then o2.S else if !o2.ft then o1.S else o1.S.meet o2.S
      some ⟨o1.ft || o2.ft, o1.rv || o2.rv, { Sm with smallArr := sa }⟩
  | .ifElseNot c t e, ms, cs => do
      let last ← ms.getLast?
      let (ec, mt, me) ← MSV.ite? last
      let (cc0, ct, ce) ← CV.ifElse? cs
      let cc ← match cc0 with | .unary .logicalNot x => some x | _ => none
      let (bc, _) ← chkExpr st A S c ms.dropLast ec cc
      let o1 ← chkStmt st A S md t me ct
      let o2 ← chkStmt st A S md e mt ce
      ensure (decide (bc ≤ 256))
      let sa := if !o1.ft && !o1.rv then o2.S.smallArr
        else if !o2.ft && !o2.rv then o1.S.smallArr
        else o1.S.smallArr.filter (o2.S.smallArr.contains ·)
      let Sm := if !o1.ft then o2.S else if !o2.ft then o1.S else o1.S.meet o2.S
      some ⟨o1.ft || o2.ft, o1.rv || o2.rv, { Sm with smallArr := sa }⟩
  | .ret1 c, ms, cs => do
      let last ← ms.getLast?
      let es ← MSV.returnValues? last
      let ces ← CV.returnValues? cs
      match es, ces, md with
      | [e], [ce], .entry [(r, 0)] => do
          let (b, _) ← chkExpr st A S c ms.dropLast e ce
          ensure ((CV.var? ce).isNone && decide (b ≤ r) && decide (r ≤ 256))
          some ⟨false, false, S⟩
      | _, _, _ => none
  | .setStorage c, ms, cs => do
      let last ← ms.getLast?
      let (f, e) ← MSV.setStorage? last
      let (lv, ce) ← CV.assign? cs
      let slot ← scalarFieldOK st f
      let (b, _) ← chkExpr st A S c ms.dropLast e ce
      ensure ((match lv with | .storage n => n == f | _ => false) && (CV.var? ce).isNone &&
        !(CV.isStorageRead ce) && decide (b ≤ 256) && !A.cleanBoolSlots && S.smallArr.isEmpty &&
        (match findFieldWriteSlots st.fields f with | some [s] => s == slot | _ => false))
      some ⟨true, false, S⟩
  | .declNone, ms, cs => do
      let (ty, x, e) ← CV.varDecl? cs
      ensure (ms.isEmpty && e.isNone && (tyFits ty 1 || isFB32Ty ty))
      some ⟨true, false,
        if isFB32Ty ty then (S.dropC x).addFB (x, 32, 0) else (S.dropC x).addEnv (x, .lit 0)⟩
  | .declBind c, ms, cs => do
      let (ty, x, oe) ← CV.varDecl? cs
      let ce ← oe
      let last ← ms.getLast?
      let (m, e) ← MSV.letVar? last
      let (b, _) ← chkExpr st A S c ms.dropLast e ce
      ensure (tyFits ty b && !((S.dropC x).mnames.contains m))
      some ⟨true, false, (S.dropC x).addLocal ⟨m, x, b, false⟩⟩
  | .declBindFB32 c, ms, cs => do
      let (ty, x, oe) ← CV.varDecl? cs
      let ce0 ← oe
      let ce ← CV.castFB32? ce0
      let last ← ms.getLast?
      let (m, e) ← MSV.letVar? last
      let (b, nr) ← chkExpr st A S c ms.dropLast e ce
      ensure (isFB32Ty ty && nr && decide (b ≤ 256) && !(S.mnames.contains m) &&
        !(S.cnames.contains x))
      some ⟨true, false, S.addLocal ⟨m, x, b, true⟩⟩
  | .declAlias me c, ms, cs => do
      let (ty, x, oe) ← CV.varDecl? cs
      let ce ← oe
      let m ← MV.read? me
      let (b, nr) ← chkExpr st A S c [] me ce
      ensure (ms.isEmpty && nr && tyFits ty b)
      some ⟨true, false, (S.dropC x).addLocal ⟨m, x, b, false⟩⟩
  | .declEnv w c, ms, cs => do
      let (ty, x, oe) ← CV.varDecl? cs
      let ce ← oe
      let (b, nr) ← chkExpr st A S c [] w.mexpr ce
      ensure (ms.isEmpty && nr && w.ok && tyFits ty b)
      some ⟨true, false, (S.dropC x).addEnv (x, w)⟩
  | .assignBind c, ms, cs => do
      let (lv, ce) ← CV.assign? cs
      let x ← (match lv with | .var y => some y | _ => none)
      let last ← ms.getLast?
      let (m, e) ← (MSV.letVar? last).orElse fun _ => MSV.assignVar? last
      let (b, _) ← chkExpr st A S c ms.dropLast e ce
      ensure ((CV.var? ce).isNone && !(CV.isStorageRead ce) && S.holdsWord x &&
        !((S.dropC x).mnames.contains m))
      some ⟨true, false, (S.dropC x).addLocal ⟨m, x, b, false⟩⟩
  | .assignAlias, ms, cs => do
      let (lv, ce) ← CV.assign? cs
      let x ← (match lv with | .var y => some y | _ => none)
      let y ← CV.var? ce
      let S' ← aliasOf S x y
      ensure (ms.isEmpty && x != y && S.holdsWord x)
      some ⟨true, false, S'⟩
  | .callVoid srcs body, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let o ← chkStmt { st with checked := true } A (calleeScope G.params srcs S.fmp S.smallArr S.consts)
        (.callee []) body ms G.body
      ensure (ts.isEmpty && ts'.isEmpty && G.returns.isEmpty && callOKAnyB S G as srcs ms)
      some ⟨true, false, { S with fmp := if o.rv then none else o.S.fmp, smallArr := o.S.smallArr }⟩
  | .callOne m bits srcs body, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let o ← chkStmt st A (calleeScope G.params srcs none S.smallArr S.consts) (.callee [(.localVar m, bits)])
        body ms G.body
      let t ← ts.head?
      ensure (ts == [t] && ts' == [t] && !o.ft && oneCoeRet G bits && S.holdsWord t &&
        callOKB st S G as srcs ms)
      some ⟨true, false, { (S.dropC t).addLocal ⟨m, t, bits, false⟩ with
        fmp := none, smallArr := o.S.smallArr }⟩
  | .retCallee c, ms, cs => do
      let ces ← CV.returnValues? cs
      match ces, md with
      | [ce], .callee [(e, bR)] => do
          let (b, _) ← chkExpr st A S c ms e ce
          ensure ((CV.var? ce).isNone && decide (b ≤ bR))
          some ⟨false, true, S⟩
      | _, _ => none
  | .ret1Var c, ms, cs => do
      let last ← ms.getLast?
      let es ← MSV.returnValues? last
      let ces ← CV.returnValues? cs
      match es, ces, md with
      | [e], [ce], .entry [(r, 0)] => do
          let x ← CV.var? ce
          let (b, nr) ← chkExpr st A S c ms.dropLast e ce
          ensure (nr && S.holdsWord x && decide (b ≤ r) && decide (r ≤ 256))
          some ⟨false, false, S⟩
      | _, _, _ => none
  | .retCalleeVar c, ms, cs => do
      let ces ← CV.returnValues? cs
      match ces, md with
      | [ce], .callee [(e, bR)] => do
          let x ← CV.var? ce
          let (b, nr) ← chkExpr st A S c ms e ce
          ensure (nr && S.holdsWord x && decide (b ≤ bR))
          some ⟨false, true, S⟩
      | _, _ => none
  | .revertCustom, ms, cs => do
      let s ← single? ms
      let (ec, name, args) ← MSV.requireError? s
      let (name', cargs) ← CV.revert? cs
      let bits ← argLinks S args cargs
      let decl ← st.P.errorDecls.find? (·.name == name)
      ensure (MV.lit? ec == some 0 && name == name' && A.errors.contains (name, bits) &&
        A.reverts && wordTysB decl.fields && decl.fields.length == bits.length)
      some ⟨false, false, S⟩
  | .storePath pv c sc, ms, cs => do
      let (lb, i, ce) ← CV.assignIndex? cs
      let last ← ms.getLast?
      let (raw, es, ev) ← MSV.setRaw? last
      let body := ms.dropLast
      let (bv, _) ← chkExpr st A S c (body.take pv) ev ce
      let (p, lay) ← chkSlot st A S sc (body.drop pv) es (.index lb.toExpr i)
      ensure (isScalarLay lay && rawFieldOk st.fields raw && decide (bv ≤ 256) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (body.drop pv)) ev && S.ptrs.any (ptrEq p) &&
        !A.cleanBoolSlots && (S.smallArr.isEmpty || sc.isMap))
      some ⟨true, false, S⟩
  | .compoundAdd pv c n1 s1 s2 ks ecs, ms, cs => do
      let (cp, ce) ← CV.compoundAdd? cs
      let last ← ms.getLast?
      let (raw', es2, et) ← MSV.setRaw? last
      let body := ms.dropLast
      let rest := body.drop (pv + n1)
      let (raw, o, t, es1, ev) ← unReadAddTail (rest.take 3)
      let ps1 := (body.drop pv).take n1
      let ps2 := rest.drop 3
      let S2 := (S.addLocals (ks.map (·.1))).addConsts ecs
      let (bv, _) ← chkExpr st A S c (body.take pv) ev ce
      let (p, lay) ← chkSlot st A S s1 ps1 es1 cp
      let (p2, lay2) ← chkSlot st A S2 s2 ps2 es2 cp
      ensure (isScalarLay lay && layEq lay lay2 && ptrEq p p2 && raw' == raw &&
        MV.lvar? et == some t && rawFieldOk st.fields raw && decide (bv ≤ 256))
      ensure (!(S.mnames.contains o) && !(S.mnames.contains t) &&
        exprOnlyEnvAndUnwrittenLocals (asgL ps1) ev &&
        exprOnlyEnvAndUnwrittenLocals [o] ev && exprOnlyEnvAndUnwrittenLocals [t] (.localVar o) &&
        exprOnlyEnvAndUnwrittenLocals [t] ev &&
        exprOnlyEnvAndUnwrittenLocals (asgL ps2) (.localVar t))
      ensure (ks.all (fun kj => aliasOKB S (ps1 ++ readAddTail raw o t es1 ev) kj.1 kj.2) &&
        S.ptrs.any (ptrEq p) && ecs.all (envAliasOKB (ps1 ++ readAddTail raw o t es1 ev)) &&
        st.checked && !A.cleanBoolSlots && S.smallArr.isEmpty)
      some ⟨true, false, S⟩
  | .retVoid, ms, cs => do
      let ces ← CV.returnValues? cs
      match md with
      | .callee [] => do
          ensure (ms.isEmpty && ces.isEmpty)
          some ⟨false, true, S⟩
      | _ => none
  | .aliasDecl, ms, cs => do
      let (x, _) ← CV.storageAlias? cs
      ensure ms.isEmpty
      some ⟨true, false, (S.dropC x).addRef x⟩
  | .aliasFrom pi, ms, cs => do
      let (x, y) ← CV.storageAliasFrom? cs
      let p ← S.ptrs[pi]?
      ensure (ms.isEmpty && p.c == y)
      some ⟨true, false, (S.dropC x).addPtr { p with c := x }⟩
  | .aliasAssignPath m sc, ms, cs => do
      let (r, h, idxs) ← CV.aliasAssignPath? cs
      let (p, lay) ← chkSlot st A S sc ms (.localVar m) (pathOf h idxs)
      ensure (p.c == h && idxs.all (idxAtomB S) && S.refs.contains r)
      some ⟨true, false, (S.dropC r).addPtr ⟨r, 0, lay, some m⟩⟩
  | .aliasFromPath m sc, ms, cs => do
      let (x, h, idxs) ← CV.aliasFromPath? cs
      let (p, lay) ← chkSlot st A S sc ms (.localVar m) (pathOf h idxs)
      ensure (p.c == h && idxs.all (idxAtomB S))
      some ⟨true, false, (S.dropC x).addPtr ⟨x, 0, lay, some m⟩⟩
  | .aliasMember pi, ms, cs => do
      let (x, h, idxs) ← CV.aliasFromPath? cs
      let p ← S.ptrs[pi]?
      let i ← single1? idxs
      let ord ← CV.word? i
      let (off, lay) ← memberAt p.layout ord
      ensure (ms.isEmpty && p.c == h && decide (ord < 2 ^ 256) && decide (p.slot + off < 2 ^ 256))
      some ⟨true, false, (S.dropC x).addPtr (p.member x off lay)⟩
  | .retPtr pi, ms, cs => do
      let ces ← CV.returnValues? cs
      match md with
      | .calleePtr r m lay => do
          let p ← S.ptrs[pi]?
          ensure (ms.isEmpty && ces.isEmpty && p.c == r && p.src == some m && p.slot == 0 &&
            layEq p.layout lay)
          some ⟨false, true, S⟩
      | _ => none
  | .callPtr m lay srcs body, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let b ← oneRet? G.returns
      let o ← chkStmt st A ((calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name)
        (.calleePtr b.name m lay) body ms G.body
      let t ← ts.head?
      ensure (ts == [t] && ts' == [t] && (!o.ft || o.S.ptrs.any (fun p => p.c == b.name &&
          p.src == some m && p.slot == 0 && layEq p.layout lay)) && b.isStorageRef &&
        !((G.params.map (·.name)).contains b.name) && S.refs.contains t &&
        callOKB st S G as srcs ms)
      some ⟨true, false, { (S.dropC t).addPtr ⟨t, 0, lay, some m⟩ with
        fmp := if o.rv then none else o.S.fmp, smallArr := o.S.smallArr,
        consts := if o.rv then S.consts else o.S.consts }⟩
  | .storePacked pv c sc, ms, cs => do
      let (lb, i, ce) ← CV.assignIndex? cs
      let (body, s1, s2) ← splitLast2 ms
      let (_, rd) ← MSV.letVar? s1
      let (_, es) ← MV.rawRead? rd
      let (p, lay) ← chkSlot st A S sc (body.drop pv) es (.index lb.toExpr i)
      let (o, b, ty) ← packedW? lay
      let (raw, old, es0, ev) ← unLaneTail o b s1 s2 ty
      let (bv, _) ← chkExpr st A S c (body.take pv) ev ce
      ensure (MV.mexprEq es0 es && rawFieldOk st.fields raw && decide (bv ≤ packedMaxBits ty b) &&
        decide (0 < b) && decide (o + b ≤ 32) &&
        exprOnlyEnvAndUnwrittenLocals (asgL (body.drop pv)) ev && !(S.mnames.contains old) &&
        exprOnlyEnvAndUnwrittenLocals [old] es && exprOnlyEnvAndUnwrittenLocals [old] ev &&
        S.ptrs.any (ptrEq p) && !A.cleanBoolSlots && S.smallArr.isEmpty)
      some ⟨true, false, S⟩
  | .aliasAssignSlot, ms, cs => do
      let s ← single? ms
      let (m, e) ← MSV.letVar? s
      let C ← MV.lit? e
      let (r, w, lay) ← CV.storageAliasAssignSlot? cs
      ensure (C == w && decide (C < 2 ^ 256) && S.refs.contains r &&
        !((S.dropC r).mnames.contains m))
      some ⟨true, false, { (S.dropC r).addPtr ⟨r, 0, lay, some m⟩ with consts := (m, .lit C) :: S.consts }⟩
  | .callEnv w bits srcs body, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let o ← chkStmt st A (calleeScope G.params srcs none S.smallArr S.consts) (.callee [(w.mexpr, bits)]) body ms G.body
      let t ← ts.head?
      ensure (ts == [t] && ts' == [t] && !o.ft && oneWordRet G && S.holdsWord t && w.ok &&
        callOKB st S G as srcs ms)
      some ⟨true, false, { (S.dropC t).addEnv (t, w) with
        fmp := if ms.isEmpty then S.fmp else none, smallArr := o.S.smallArr }⟩
  | .emit as, ms, cs => do
      let last ← ms.getLast?
      let (name, es) ← MSV.emit? last
      let (name', ces) ← CV.emitEvent? cs
      let bits ← chkArgs st A S as ms.dropLast es ces
      let bs ← (A.events.find? (·.1 == name)).map (·.2)
      ensure (name == name' && widthsLeB bits bs)
      some ⟨true, false, S⟩
  | .revertEmpty, ms, cs => do
      let r ← CV.revertError? cs
      let s ← single? ms
      ensure (MSV.isRevertEmpty s && r.isNone)
      some ⟨false, false, S⟩
  | .revertString, ms, cs => do
      let s ← single? ms
      let (c, m) ← MSV.require? s
      let r ← CV.revertError? cs
      ensure (MV.lit? c == some 0 && r == some m)
      some ⟨false, false, S⟩
  | .requireString c, ms, cs => do
      let last ← ms.getLast?
      let (ec, m) ← MSV.require? last
      let (cc, r) ← CV.requireStmt? cs
      let (bc, _) ← chkExpr st A S c ms.dropLast ec cc
      ensure (r == some m && decide (bc ≤ 256))
      some ⟨true, false, S⟩
  | .assert c, ms, cs => do
      let last ← ms.getLast?
      let ec ← MSV.assertIte? last
      let cc ← CV.assertStmt? cs
      let (bc, _) ← chkExpr st A S c ms.dropLast ec cc
      ensure (decide (bc ≤ 256))
      some ⟨true, false, S⟩
  | .unchecked b, ms, cs => do
      let body ← CV.unchecked? cs
      let o ← chkStmt { st with checked := false } A S md b ms body
      ensure (declsOf body).isEmpty
      some o
  | .callNamed m bits srcs body, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let b ← oneRet? G.returns
      let o ← chkStmt st A { calleeScopeN G.params srcs b.name with smallArr := S.smallArr }
        (.callee [(.localVar m, bits)]) body ms G.body
      let t ← ts.head?
      let l ← o.S.locals.find? (fun l => l.c == b.name && !l.fb32)
      ensure (ts == [t] && ts' == [t] && isWordTyC b.ty && !b.isStorageRef &&
        !((G.params.map (·.name)).contains b.name) && l.m == m && decide (l.bits ≤ bits) &&
        S.holdsWord t && callOKB st S G as srcs ms)
      some ⟨true, false, { (S.dropC t).addLocal ⟨m, t, bits, false⟩ with
        fmp := none, smallArr := o.S.smallArr }⟩
  | .captureLit, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let ss ← CV.block? inner
      let s1 ← single1? ss
      let ces ← CV.returnValues? s1
      let ce ← single1? ces
      let k ← CV.word? ce
      let r ← single1? ts
      ensure (ms.isEmpty && decide (k < 2 ^ 256) && S.holdsWord r)
      some ⟨true, false, (S.dropC r).addEnv (r, .lit k)⟩
  | .captureLitFB, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let ss ← CV.block? inner
      let s1 ← single1? ss
      let ces ← CV.returnValues? s1
      let ce ← single1? ces
      let k ← CV.word? ce
      let r ← single1? ts
      let x ← S.fb.find? (·.1 == r)
      ensure (ms.isEmpty && decide (k < 2 ^ 256))
      some ⟨true, false, (S.dropC r).addFB (r, x.2.1, k)⟩
  | .ret1FB c, ms, cs => do
      let last ← ms.getLast?
      let es ← MSV.returnValues? last
      let ces ← CV.returnValues? cs
      match es, ces, md with
      | [e], [ce], .entry [(rb, sh)] => do
          let v ← CV.word? ce
          let (b, nr) ← chkExpr st A S c ms.dropLast e (.word (v * 2 ^ sh))
          ensure (nr && decide (b ≤ 256) && decide (v < 2 ^ rb) && decide (rb + sh ≤ 256))
          some ⟨false, false, S⟩
      | _, _, _ => none
  | .retMany as, ms, cs => do
      let ces ← CV.returnValues? cs
      let last ← ms.getLast?
      let es ← MSV.returnValues? last
      let bs ← chkArgs st A S as ms.dropLast es ces
      match md with
      | .entry rs =>
          ensure (rs.all (·.2 == 0) && widthsLeB bs (rs.map (·.1)) &&
            rs.all (fun r => decide (r.1 ≤ 256)) &&
            ces.all (fun ce => match CV.var? ce with | some x => S.holdsWord x | none => true))
          some ⟨false, false, S⟩
      | _ => none
  | .itePost n nd c t e, ms, cs => do
      let (cc, ct, ce) ← CV.ifElse? cs
      let rest0 := ms.drop n
      let ds := rest0.take nd
      let (ec, mt, me, post) ← match rest0.drop nd with
        | m :: post => MSV.ite? m |>.map fun (ec, mt, me) => (ec, mt, me, post)
        | [] => none
      let (bc, _) ← chkExpr st A S c (ms.take n) ec cc
      let o1 ← chkStmt st A S md t (mt ++ post) ct
      let o2 ← chkStmt st A S md e (me ++ post) ce
      let dasg := asgL ds
      ensure (decide (bc ≤ 256) && deadLetsB ds &&
        S.mnames.all (!dasg.contains ·) && exprOnlyEnvAndUnwrittenLocals dasg ec &&
        !o1.ft && !o2.ft && o1.rv == o2.rv)
      some ⟨false, o1.rv, { S with smallArr := o1.S.smallArr.filter (o2.S.smallArr.contains ·) }⟩
  | .revertCustomArgs as, ms, cs => do
      let last ← ms.getLast?
      let (ec, name, args) ← MSV.requireError? last
      let (name', cargs) ← CV.revert? cs
      let bits ← chkArgs st A S as ms.dropLast args cargs
      let bs' ← (A.errors.find? (·.1 == name)).map (·.2)
      let decl ← st.P.errorDecls.find? (·.name == name)
      ensure (MV.lit? ec == some 0 && name == name' && widthsLeB bits bs' &&
        A.reverts && wordTysB decl.fields && decl.fields.length == bs'.length)
      some ⟨false, false, S⟩
  | .requireCustomArgs nc c as, ms, cs => do
      let last ← ms.getLast?
      let (ec, name, args) ← MSV.requireError? last
      let (cc, name', cargs) ← CV.requireCustom? cs
      let pre := ms.dropLast
      let pc := pre.take nc
      let pa := pre.drop nc
      let (bc, _) ← chkExpr st A S c pc ec cc
      let bits ← chkArgs st A S as pa args cargs
      let bs' ← (A.errors.find? (·.1 == name)).map (·.2)
      ensure (name == name' && decide (bc ≤ 256) && widthsLeB bits bs' &&
        exprOnlyEnvAndUnwrittenLocals (asgL pa) ec)
      some ⟨true, false, S⟩
  | .retCalleeMany as, ms, cs => do
      let ces ← CV.returnValues? cs
      match md with
      | .callee rs => do
          let bits ← chkArgs st A S as ms (rs.map Prod.fst) ces
          ensure (widthsLeB bits (rs.map Prod.snd) &&
            ces.all (fun ce => match CV.var? ce with | some x => S.holdsWord x | none => true))
          some ⟨false, true, S⟩
      | _ => none
  | .callTwo m1 m2 k1 k2 srcs body, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let o ← chkStmt st A (calleeScope G.params srcs none S.smallArr)
        (.callee [(.localVar m1, k1), (.localVar m2, k2)]) body ms G.body
      match ts with
      | [t1, t2] => do
          ensure (ts' == [t1, t2] && t1 != t2 && !o.ft && twoCoeRet G k1 k2 &&
            S.holdsWord t1 && S.holdsWord t2 && callOKB st S G as srcs ms)
          some ⟨true, false,
            { (((S.dropC t1).dropC t2).addLocal ⟨m1, t1, k1, false⟩).addLocal ⟨m2, t2, k2, false⟩
              with fmp := none, smallArr := o.S.smallArr }⟩
      | _ => none
  | .captureVoid b, ms, cs => do
      let (_, body) ← CV.captureReturn? cs
      let o ← chkStmt st A S (.callee []) b ms body
      ensure (!o.rv && (declsOf body).isEmpty)
      some ⟨o.ft, false, o.S⟩
  | .aliasFromPathOff m sc, ms, cs => do
      let (x, h, idxs) ← CV.aliasFromPath? cs
      let last ← idxs.getLast?
      let ord ← CV.word? last
      let base := idxs.dropLast
      let (p, lay0) ← chkSlot st A S sc ms (.localVar m) (pathOf h base)
      let (off, lay) ← memberAt lay0 ord
      ensure (p.c == h && base.all (idxAtomB S) && decide (ord < 2 ^ 256))
      some ⟨true, false, (S.dropC x).addPtr ⟨x, off, lay, some m⟩⟩
  | .compoundWrap isSub pv c n1 s1 s2 ks ecs, ms, cs => do
      let (isSub', cp, ce) ← CV.compoundWrap? cs
      let last ← ms.getLast?
      let (raw', es2, ew) ← MSV.setRaw? last
      let (eo, ev) ← if isSub then MV.sub? ew else MV.add? ew
      let body := ms.dropLast
      let rest := body.drop (pv + n1)
      let readS ← rest.head?
      let (o, er) ← MSV.letVar? readS
      let (raw, es1) ← MV.rawRead? er
      let ps1 := (body.drop pv).take n1
      let ps2 := rest.drop 1
      let S2 := (S.addLocals (ks.map (·.1))).addConsts ecs
      let (bv, _) ← chkExpr st A S c (body.take pv) ev ce
      let (p, lay) ← chkSlot st A S s1 ps1 es1 cp
      let (p2, lay2) ← chkSlot st A S2 s2 ps2 es2 cp
      let L := ps1 ++ [.letVar o (.storageArrayElement raw es1)]
      ensure (isSub' == isSub && !st.checked && isScalarLay lay && layEq lay lay2 && ptrEq p p2 &&
        raw' == raw && MV.lvar? eo == some o && rawFieldOk st.fields raw && decide (bv ≤ 256))
      ensure (!(S.mnames.contains o) && exprOnlyEnvAndUnwrittenLocals (asgL ps1) ev &&
        exprOnlyEnvAndUnwrittenLocals [o] ev && exprOnlyEnvAndUnwrittenLocals (asgL ps2) ev &&
        exprOnlyEnvAndUnwrittenLocals (asgL ps2) (.localVar o))
      ensure (ks.all (fun kj => aliasOKB S L kj.1 kj.2) && S.ptrs.any (ptrEq p) &&
        ecs.all (envAliasOKB L) && !A.cleanBoolSlots && S.smallArr.isEmpty)
      some ⟨true, false, S⟩
  | .assignAliasFB32 i, ms, cs => do
      let (lv, ce) ← CV.assign? cs
      let x ← (match lv with | .var y => some y | _ => none)
      let y ← CV.var? ce
      let l ← S.locals[i]?
      ensure (ms.isEmpty && l.c == y && l.fb32 && decide (l.bits ≤ 256) && S.holdsFB32 x)
      some ⟨true, false, (S.dropC x).addLocal ⟨l.m, x, l.bits, true⟩⟩
  | .declAliasFB32 i, ms, cs => do
      let (ty, x, init) ← CV.varDecl? cs
      let ce ← init
      let y ← CV.var? ce
      let l ← S.locals[i]?
      ensure (ms.isEmpty && isFB32Ty ty && l.c == y && l.fb32 && decide (l.bits ≤ 256))
      some ⟨true, false, (S.dropC x).addLocal ⟨l.m, x, l.bits, true⟩⟩
  | .callKeccakEncode pv qv hv srcs, ms, cs => do
      let (ts, inner) ← CV.captureReturn? cs
      let (ts', g, args) ← CV.internalCall? inner
      let as ← argVars args
      let G ← st.lk g
      let b ← oneRet? G.returns
      let (preSS, tys) ← keccakBodyParts? G.params G.body
      let es ← unMstoreWords pv 0 ((ms.drop 5).take srcs.length)
      let t ← ts.head?
      let fp ← S.fmp
      ensure (ts == [t] && ts' == [t] && isFB32Ty b.ty &&
        preSS.all (isKeccakHelperPre G.params) && S.holdsFB32 t &&
        decide (128 ≤ fp) && decide (fp + 32 * es.length ≤ 18446744073709551615) && pv != qv &&
        A.wordEncodeKeccak && tys.length == srcs.length &&
        (tys.zip srcs).all (fun p => abiWordFitsB p.1 p.2) &&
        es.length == srcs.length &&
        (srcs.zip es).all (fun p => argSrcMatchesExprB p.1 p.2) &&
        es.all (fun e => exprOnlyEnvAndUnwrittenLocals [pv, qv] e &&
          exprOnlyEnvAndUnwrittenLocals [] e) &&
        mstmtListEq ms (keccakEncodeModel pv qv hv es) && callOKB st S G as srcs ms)
      some ⟨true, false, { (S.dropC t).addLocal ⟨hv, t, 256, true⟩
        with fmp := some (fp + 32 * es.length) }⟩
  | .ret1Enum raw t1 t2 t3 o maxVal sc, ms, cs => do
      let ces ← CV.returnValues? cs
      let [ce] := ces | none
      let (b, ci) ← CV.index? ce
      let r ← match md with | .entry [(r, 0)] => some r | _ => none
      let pre := ms.take (ms.length - 5)
      let tail := ms.drop (ms.length - 5)
      let m0 ← tail.head?
      let (_, e0) ← MSV.letVar? m0
      let (_, _, es) ← unPackedRead1? e0
      let (p, lay) ← chkSlot st A S sc pre es (Expr.index b ci)
      let layOk := match lay with
        | .packedScalar o' 1 false (.enumStorage mv') => o' == o && mv' == maxVal
        | _ => false
      ensure (layOk && S.ptrs.any (ptrEq p) && rawFieldOk st.fields raw &&
        decide (o + 1 ≤ 32) && decide (maxVal < 255) && decide (8 ≤ r) &&
        mstmtListEq tail (enumReadTail raw t1 t2 t3 o maxVal es))
      some ⟨false, false, S⟩
  | .storeBoolClean pv c sc, ms, cs => do
      let (lb, i, ce) ← CV.assignIndex? cs
      let (body, s1, s2) ← splitLast2 ms
      let (_, rd) ← MSV.letVar? s1
      let (_, es) ← MV.rawRead? rd
      let (p, lay) ← chkSlot st A S sc (body.drop pv) es (.index lb.toExpr i)
      let (raw, old, es0, ev) ← unLaneTail 0 1 s1 s2 .bool
      let (bv, _) ← chkExpr st A S c (body.take pv) ev ce
      let isBoolLay := match lay with | .scalar .bool => true | _ => false
      ensure (A.cleanBoolSlots && isBoolLay && MV.mexprEq es0 es && rawFieldOk st.fields raw &&
        decide (bv ≤ 1) && exprOnlyEnvAndUnwrittenLocals (asgL (body.drop pv)) ev &&
        !(S.mnames.contains old) && exprOnlyEnvAndUnwrittenLocals [old] es &&
        exprOnlyEnvAndUnwrittenLocals [old] ev && S.ptrs.any (ptrEq p) && S.smallArr.isEmpty)
      some ⟨true, false, S⟩
  | .declIncDecSlot sc, ms, cs => do
      let (ty, x, init) ← CV.varDecl? cs
      let ce ← init
      let cp ← incDecAdd1Target? ce
      let isU256 := match ty with | .uint256 => true | _ => false
      if ms.length < 6 then none else
      let ps := ms.take (ms.length - 6)
      let tail := ms.drop (ms.length - 6)
      let (raw, t0, t1, t3, t2, es) ← unIncDecTail tail
      let (_, lay) ← chkSlot st A S sc ps es cp
      ensure (isU256 && isScalarLay lay && rawFieldOk st.fields raw && st.checked &&
        !A.cleanBoolSlots && S.smallArr.isEmpty && !(S.cnames.contains x) &&
        !(S.mnames.contains t0) && !(S.mnames.contains t1) && !(S.mnames.contains t3) &&
        !(S.mnames.contains t2) && t1 != t3 &&
        exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es)
      some ⟨true, false, S.addLocal ⟨t2, x, 256, false⟩⟩
  | .deletePath sc, ms, cs => do
      let (lb, i) ← CV.deleteIndex? cs
      let last ← ms.getLast?
      let (raw, es, ez) ← MSV.setRaw? last
      let (_, lay) ← chkSlot st A S sc ms.dropLast es (.index lb.toExpr i)
      ensure (isScalarLay lay && rawFieldOk st.fields raw && MV.lit? ez == some 0 &&
        !A.cleanBoolSlots && (S.smallArr.isEmpty || sc.isMap))
      some ⟨true, false, S⟩
  | .arrayPushFB32 sc li castFB32, ms, cs => do
      let (base, arg) ← CV.arrayPushRef0? cs
      let l ← S.locals[li]?
      let argOk := if castFB32 then
          match arg with | .castOp (.fixedBytes 32) 32 (.var y) => y == l.c | _ => false
        else CV.var? arg == some l.c
      if ms.length < 8 then none else
      let ps := ms.take (ms.length - 8)
      let tail := ms.drop (ms.length - 8)
      let (raw, tLen, tNew, tBase, tSlot, es, m) ← unArrayPushTail tail
      let (p, lay) ← chkSlot st A S sc ps es (.index (.var base) (.word 0))
      let isDynFB32 := match lay with | .dynamicArray (.scalar (.fixedBytes 32)) => true | _ => false
      let pLayOk := match p.layout with | .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: _) => true | _ => false
      let s0 ← ptrConstSlot? S p
      ensure (A.arrayKeccak && rawFieldOk st.fields raw && !A.cleanBoolSlots &&
        S.ptrs.any (ptrEq p) && p.c == base && isDynFB32 && pLayOk && S.smallArr.contains s0 &&
        argOk && l.fb32 && decide (l.bits ≤ 256) && m == l.m &&
        exprOnlyEnvAndUnwrittenLocals [tLen, tNew] es &&
        S.mnames.all (fun n => !(asgL ms).contains n) &&
        tBase != tLen && tNew != tLen &&
        l.m != tLen && l.m != tNew && l.m != tBase && l.m != tSlot)
      some ⟨true, false, { S with smallArr := S.smallArr.filter (· != s0), fmp := none }⟩
  | .arrayPopFB32 sc, ms, cs => do
      let base ← CV.arrayPopRef0? cs
      if ms.length < 8 then none else
      let ps := ms.take (ms.length - 8)
      let tail := ms.drop (ms.length - 8)
      let (raw, tLen, tNew, tBase, tSlot, es) ← unArrayPopTail tail
      let (p, lay) ← chkSlot st A S sc ps es (.index (.var base) (.word 0))
      let isDynFB32 := match lay with | .dynamicArray (.scalar (.fixedBytes 32)) => true | _ => false
      let pLayOk := match p.layout with | .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: _) => true | _ => false
      let limOk := S.smallArr.isEmpty || (match ptrConstSlot? S p with
        | some s0 => S.smallArr.contains s0 | none => false)
      ensure (A.arrayKeccak && rawFieldOk st.fields raw && !A.cleanBoolSlots &&
        S.ptrs.any (ptrEq p) && p.c == base && isDynFB32 && pLayOk && limOk &&
        exprOnlyEnvAndUnwrittenLocals [tLen, tNew] es &&
        exprOnlyEnvAndUnwrittenLocals [tLen, tNew, tBase, tSlot] es &&
        S.mnames.all (fun n => !(asgL ms).contains n) &&
        tBase != tNew && tSlot != tNew)
      some ⟨true, false, { S with fmp := none }⟩
  | .declArrayElemFB32 sc li, ms, cs => do
      let (ty, x, init) ← CV.varDecl? cs
      let (cp, ci) ← CV.indexVar? init
      let l ← S.locals[li]?
      if ms.length < 8 then none else
      let ps := ms.take (ms.length - 8)
      let tail := ms.drop (ms.length - 8)
      let (raw, tIdx, tLen, tBase, tSlot, tVal, m, es, mIdx) ← unArrayElemReadTail tail
      let (p, lay) ← chkSlot st A S sc ps es cp
      let isDynFB32 := match lay with | .dynamicArray (.scalar (.fixedBytes 32)) => true | _ => false
      ensure (A.arrayKeccak && rawFieldOk st.fields raw && isFB32Ty ty && isDynFB32 &&
        S.ptrs.any (ptrEq p) && l.c == ci && !l.fb32 && decide (l.bits ≤ 256) && mIdx == l.m &&
        !(S.cnames.contains x) &&
        exprOnlyEnvAndUnwrittenLocals [tIdx] es &&
        exprOnlyEnvAndUnwrittenLocals [tIdx, tLen] es &&
        S.mnames.all (fun n => !(asgL ms).contains n) &&
        tIdx != tLen && tBase != tIdx)
      some ⟨true, false, { S.addLocal ⟨m, x, 256, true⟩ with fmp := none }⟩
  | .storeArrayElemFB32 sc li lv, ms, cs => do
      let (lb, ci, y) ← CV.assignIndexVar? cs
      let lI ← S.locals[li]?
      let lV ← S.locals[lv]?
      if ms.length < 8 then none else
      let ps := ms.take (ms.length - 8)
      let tail := ms.drop (ms.length - 8)
      let (raw, tVal, tIdx, tLen, tBase, tSlot, es, mVal, mIdx) ← unArrayElemStoreTail tail
      let (p, lay) ← chkSlot st A S sc ps es lb.toExpr
      let isDynFB32 := match lay with | .dynamicArray (.scalar (.fixedBytes 32)) => true | _ => false
      let pLayOk := match p.layout with | .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: _) => true | _ => false
      let limOk := S.smallArr.isEmpty || (match ptrConstSlot? S p, lb.toExpr with
        | some s0, .index (.var pC) (.word 0) => pC == p.c && S.smallArr.contains s0
        | _, _ => false)
      ensure (A.arrayKeccak && rawFieldOk st.fields raw && !A.cleanBoolSlots &&
        S.ptrs.any (ptrEq p) && isDynFB32 && pLayOk && limOk &&
        lI.c == ci && !lI.fb32 && decide (lI.bits ≤ 256) && mIdx == lI.m &&
        lV.c == y && lV.fb32 && decide (lV.bits ≤ 256) && mVal == lV.m &&
        exprOnlyEnvAndUnwrittenLocals [tVal] (.localVar lI.m) &&
        exprOnlyEnvAndUnwrittenLocals [tVal, tIdx] es &&
        exprOnlyEnvAndUnwrittenLocals [tVal, tIdx, tLen, tBase] es &&
        S.mnames.all (fun n => !(asgL ms).contains n) &&
        tIdx != tLen && tBase != tIdx &&
        tVal != tIdx && tVal != tLen && tVal != tBase && tVal != tSlot)
      some ⟨true, false, { S with fmp := none }⟩

/-- Check a SolidCore statement list against a model list. -/
def chkList (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) :
    LC → List MStmt → List CStmt → Option SOut
  | .nil, ms, ss => do
      ensure (ms.isEmpty && ss.isEmpty)
      some ⟨true, false, S⟩
  | .cons n h t, ms, ss =>
      match ss with
      | s :: ss' => do
          let o1 ← chkStmt st A S md h (ms.take n) s
          let o ← chkList st A o1.S md t (ms.drop n) ss'
          ensure (o1.ft && !o1.rv)
          some o
      | [] => none
  | .exit h, ms, ss =>
      match ss with
      | s :: _ => do
          let o ← chkStmt st A S md h ms s
          ensure (!o.ft)
          some ⟨false, o.rv, o.S⟩
      | [] => none
  | .getter raw rest, ms, ss =>
      match ms with
      | m :: ms' => do
          let (raw', lit) ← MSV.letVar? m
          let C ← MV.lit? lit
          let (g, r, h, ss') ← unGetterPrelude ss
          let G ← st.lk g
          let (C', lay) ← getterShape G
          let o ← chkList st A (S.withRoot raw h C lay) md rest ms' ss'
          ensure (raw' == raw && C' == C && decide (C < 2 ^ 256) && !(S.mnames.contains raw) &&
            !(S.cnames.contains r) && !(S.cnames.contains h))
          some o
      | [] => none
  | .mlet x c rest, ms, ss =>
      match ms with
      | m :: ms' => do
          let (t, e) ← MSV.letVar? m
          let (b, nr) ← chkExpr st A S c [] e (.var x)
          let o ← chkList st A (S.addLocal ⟨t, x, b, false⟩) md rest ms' ss
          ensure (nr && !(S.mnames.contains t) && S.holdsWord x)
          some o
      | [] => none
  | .dlet rest, ms, ss =>
      match ms with
      | m :: ms' => do
          let (t, e) ← MSV.letVar? m
          let o ← chkList st A S md rest ms' ss
          ensure (totalE e && !(S.mnames.contains t))
          some o
      | [] => none
  | .iteMerge n nd c k t rest, ms, ss =>
      match ss with
      | s :: ss' => do
          let (cc, ct, ce) ← CV.ifElse? s
          let m0 ← (ms.drop (n + nd)).head?
          let (ec, mt, me) ← MSV.ite? m0
          let ds := (ms.drop n).take nd
          let (bc, _) ← chkExpr st A S c (ms.take n) ec cc
          let ot ← chkStmt st A S md t (mt.take k) ct
          let o ← chkList st A S md rest (me ++ (ms.drop (n + nd)).tail) ss'
          ensure (CV.isSkip ce && !ot.ft && !ot.rv && decide (bc ≤ 256) && deadLetsB ds &&
            S.mnames.all (fun x => !(asgL ds).contains x) &&
            exprOnlyEnvAndUnwrittenLocals (asgL ds) ec)
          some o
      | [] => none
  | .iteHoist neg i body rest, ms, ss =>
      match ms, ss with
      | m0 :: m1 :: post, s0 :: s1 :: ss' => do
          let l ← S.locals[i]?
          let (r, e0) ← MSV.letVar? m0
          let (ec, mt, me) ← MSV.ite? m1
          let (ty, h2, oe) ← CV.varDecl? s0
          let ce0 ← oe
          let (cc, ct, ce) ← CV.ifElse? s1
          let tyOk := match ty with | .bool => true | _ => false
          let ccOk := match neg, cc with
            | false, .var v => v == h2
            | true, .unary .logicalNot (.var v) => v == h2
            | _, _ => false
          let S1 := (S.dropC h2).addLocal ⟨r, h2, 1, false⟩
          let Sct := (S.dropC h2).addEnv (h2, .lit (if neg then 0 else 1))
          let ob ← chkStmt st A Sct md body (if neg then me else mt) ct
          let Sm := S1.meet ob.S
          let o ← chkList st A Sm md rest post ss'
          ensure (tyOk && ccOk && CV.isSkip ce && !l.fb32 && decide (l.bits ≤ 1) &&
            !(S.mnames.contains r) && MV.lvar? e0 == some l.m && MV.lvar? ec == some l.m &&
            CV.var? ce0 == some l.c && (if neg then mt else me).isEmpty && ob.ft && !ob.rv)
          some o
      | _, _ => none
  | .deadGuard i rest, ms, ss =>
      match ms with
      | .ite (.lt (.localVar m) (.literal k)) [] [.panicCode (.literal 33)] :: ms' => do
          let l ← S.locals[i]?
          let o ← chkList st A S md rest ms' ss
          ensure (l.m == m && decide (2 ^ l.bits ≤ k) && decide (k < 2 ^ 256))
          some o
      | _ => none
  | .iteNotCallEq0 pi li ec t e, ms, ss => do
      let (h, a0, pC, a1, vC, r, g, ct, ce) ← CV.iteNotCallStmts? ss
      let (pre, c, me0, dead, mt, me) ← CV.iteNotCallModel? ms
      let p ← S.ptrs[pi]?
      let l ← S.locals[li]?
      let G ← st.lk g
      let (p0, p1) ← CV.pair? G.params
      let b0 ← CV.single? G.returns
      let ce0 ← CV.neZeroRetBody? G.body
      let Sg := calleeScope G.params [.ptr p, .loc l] none S.smallArr S.consts
      let (be, nr) ← chkExpr st A Sg ec pre me0 ce0
      let ot ← chkStmt st A { S with fmp := none } md t mt ct
      let oe ← chkStmt st A { S with fmp := none } md e me ce
      ensure (st.checked && CV.isCalleeMode md && p.c == pC && l.c == vC && l.fb32 && decide (l.bits ≤ 256) &&
        p0.isStorageRef && CV.isFB32Ty p1.ty && CV.isBoolTy b0.ty && p0.name != p1.name &&
        !(S.cnames.contains h) && a0 != l.c && a1 != a0 && r != a0 && r != a1 && r != h &&
        a0 != h && a1 != h && !(S.mnames.contains c) && CV.deadOkB S.mnames c dead &&
        be == 256 && nr && S.mnames.all (fun n => !(asgL pre).contains n) &&
        !ot.ft && !oe.ft && ot.rv == oe.rv)
      let sa := ot.S.smallArr.filter (fun s => oe.S.smallArr.contains s)
      some ⟨false, ot.rv, { S with fmp := none, smallArr := sa }⟩
end

end VeritySolidCore.Direct
