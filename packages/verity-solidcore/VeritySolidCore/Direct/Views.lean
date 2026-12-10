import VeritySolidCore.Direct.Entry

/-!
# Views of the two syntaxes for the checker

The direct checker inspects both programs through small partial "views" (`lit?`, `binary?`,
…), each with a one-line inversion lemma. Its soundness proof then never case-splits over all
constructors of either syntax. `mexprEq` is a Bool equality on the fragment of model
expressions that appear as operand results (atoms, arithmetic, comparisons, masks), sound by
`mexprEq_sound`.
-/

namespace VeritySolidCore.Direct

open SolidCore.Solidity.Source

/-! ## Model expressions -/

namespace MV

def lit? : MExpr → Option Nat | .literal n => some n | _ => none
def read? : MExpr → Option String | .localVar x => some x | .param x => some x | _ => none
def lvar? : MExpr → Option String | .localVar x => some x | _ => none
def bitAnd? : MExpr → Option (MExpr × MExpr) | .bitAnd a b => some (a, b) | _ => none
def lt? : MExpr → Option (MExpr × MExpr) | .lt a b => some (a, b) | _ => none
def gt? : MExpr → Option (MExpr × MExpr) | .gt a b => some (a, b) | _ => none
def add? : MExpr → Option (MExpr × MExpr) | .add a b => some (a, b) | _ => none
def shr? : MExpr → Option (MExpr × MExpr) | .shr a b => some (a, b) | _ => none
def sub? : MExpr → Option (MExpr × MExpr) | .sub a b => some (a, b) | _ => none
def storage? : MExpr → Option String | .storage f => some f | _ => none
def immutable? : MExpr → Option String | .immutable n => some n | _ => none
def rawRead? : MExpr → Option (String × MExpr) | .storageArrayElement f i => some (f, i) | _ => none
def keccak? : MExpr → Option (MExpr × MExpr) | .keccak256 a b => some (a, b) | _ => none
def cdload? : MExpr → Option MExpr | .calldataload a => some a | _ => none
def notnot? : MExpr → Option MExpr | .logicalNot (.logicalNot a) => some a | _ => none
def bitNot? : MExpr → Option MExpr | .bitNot a => some a | _ => none

theorem lit?_eq {e : MExpr} {n : Nat} (h : lit? e = some n) : e = .literal n := by
  unfold lit? at h; split at h <;> simp_all
theorem lvar?_eq {e : MExpr} {x : String} (h : lvar? e = some x) : e = .localVar x := by
  unfold lvar? at h; split at h <;> simp_all
theorem read?_eq {e : MExpr} {x : String} (h : read? e = some x) :
    e = .localVar x ∨ e = .param x := by
  unfold read? at h; split at h <;> simp_all
theorem bitAnd?_eq {e a b : MExpr} (h : bitAnd? e = some (a, b)) : e = .bitAnd a b := by
  unfold bitAnd? at h; split at h <;> simp_all
theorem lt?_eq {e a b : MExpr} (h : lt? e = some (a, b)) : e = .lt a b := by
  unfold lt? at h; split at h <;> simp_all
theorem gt?_eq {e a b : MExpr} (h : gt? e = some (a, b)) : e = .gt a b := by
  unfold gt? at h; split at h <;> simp_all
theorem add?_eq {e a b : MExpr} (h : add? e = some (a, b)) : e = .add a b := by
  unfold add? at h; split at h <;> simp_all
theorem sub?_eq {e a b : MExpr} (h : sub? e = some (a, b)) : e = .sub a b := by
  unfold sub? at h; split at h <;> simp_all
theorem shr?_eq {e a b : MExpr} (h : shr? e = some (a, b)) : e = .shr a b := by
  unfold shr? at h; split at h <;> simp_all
theorem storage?_eq {e : MExpr} {f : String} (h : storage? e = some f) : e = .storage f := by
  unfold storage? at h; split at h <;> simp_all
theorem immutable?_eq {e : MExpr} {n : String} (h : immutable? e = some n) : e = .immutable n := by
  unfold immutable? at h; split at h <;> simp_all
theorem rawRead?_eq {e : MExpr} {f : String} {i : MExpr} (h : rawRead? e = some (f, i)) :
    e = .storageArrayElement f i := by
  unfold rawRead? at h; split at h <;> simp_all
theorem keccak?_eq {e a b : MExpr} (h : keccak? e = some (a, b)) : e = .keccak256 a b := by
  unfold keccak? at h; split at h <;> simp_all
theorem notnot?_eq {e a : MExpr} (h : notnot? e = some a) : e = .logicalNot (.logicalNot a) := by
  unfold notnot? at h; split at h <;> simp_all
theorem cdload?_eq {e a : MExpr} (h : cdload? e = some a) : e = .calldataload a := by
  unfold cdload? at h; split at h <;> simp_all
theorem bitNot?_eq {e a : MExpr} (h : bitNot? e = some a) : e = .bitNot a := by
  unfold bitNot? at h; split at h <;> simp_all

/-- Equality on the operand fragment (false outside it). -/
def mexprEq : MExpr → MExpr → Bool
  | .literal n, b => lit? b == some n
  | .localVar x, b => lvar? b == some x
  | .param x, b => match b with | .param y => x == y | _ => false
  | .add a1 a2, b => match add? b with
      | some (b1, b2) => mexprEq a1 b1 && mexprEq a2 b2 | none => false
  | .bitAnd a1 a2, b => match bitAnd? b with
      | some (b1, b2) => mexprEq a1 b1 && mexprEq a2 b2 | none => false
  | .lt a1 a2, b => match lt? b with
      | some (b1, b2) => mexprEq a1 b1 && mexprEq a2 b2 | none => false
  | _, _ => false

theorem mexprEq_sound : ∀ {a b : MExpr}, mexprEq a b = true → a = b
  | .literal n, b, h => by simp only [mexprEq, beq_iff_eq] at h; exact (lit?_eq h).symm
  | .localVar x, b, h => by simp only [mexprEq, beq_iff_eq] at h; exact (lvar?_eq h).symm
  | .param x, b, h => by
      cases b <;> simp_all [mexprEq]
  | .add a1 a2, b, h => by
      simp only [mexprEq] at h; split at h
      · rename_i b1 b2 hb
        simp only [Bool.and_eq_true] at h
        rw [add?_eq hb, mexprEq_sound h.1, mexprEq_sound h.2]
      · cases h
  | .bitAnd a1 a2, b, h => by
      simp only [mexprEq] at h; split at h
      · rename_i b1 b2 hb
        simp only [Bool.and_eq_true] at h
        rw [bitAnd?_eq hb, mexprEq_sound h.1, mexprEq_sound h.2]
      · cases h
  | .lt a1 a2, b, h => by
      simp only [mexprEq] at h; split at h
      · rename_i b1 b2 hb
        simp only [Bool.and_eq_true] at h
        rw [lt?_eq hb, mexprEq_sound h.1, mexprEq_sound h.2]
      · cases h

end MV

/-! ## Model statements -/

namespace MSV

def letVar? : MStmt → Option (String × MExpr) | .letVar x e => some (x, e) | _ => none
def assignVar? : MStmt → Option (String × MExpr) | .assignVar x e => some (x, e) | _ => none
def ite? : MStmt → Option (MExpr × List MStmt × List MStmt)
  | .ite c t e => some (c, t, e) | _ => none
def mstore? : MStmt → Option (MExpr × MExpr) | .mstore a b => some (a, b) | _ => none
def requireError? : MStmt → Option (MExpr × String × List MExpr)
  | .requireError c n as => some (c, n, as) | _ => none
def returnValues? : MStmt → Option (List MExpr) | .returnValues es => some es | _ => none
def setStorage? : MStmt → Option (String × MExpr) | .setStorage f e => some (f, e) | _ => none
def setRaw? : MStmt → Option (String × MExpr × MExpr)
  | .setStorageArrayElement f i v => some (f, i, v) | _ => none
def isStop : MStmt → Bool | .stop => true | _ => false
def isRevertEmpty : MStmt → Bool | .revertEmpty => true | _ => false
def isPanicOverflow : MStmt → Bool | .panic .arithmeticOverflow => true | _ => false
def emit? : MStmt → Option (String × List MExpr) | .emit n es => some (n, es) | _ => none
def require? : MStmt → Option (MExpr × String) | .require c m => some (c, m) | _ => none
/-- The model's `assert(c)`: `if c {} else { panic(1) }`. -/
def assertIte? : MStmt → Option MExpr
  | .ite c [] [.panicCode (.literal 1)] => some c | _ => none

theorem letVar?_eq {s : MStmt} {x : String} {e : MExpr} (h : letVar? s = some (x, e)) :
    s = .letVar x e := by unfold letVar? at h; split at h <;> simp_all
theorem assignVar?_eq {s : MStmt} {x : String} {e : MExpr} (h : assignVar? s = some (x, e)) :
    s = .assignVar x e := by unfold assignVar? at h; split at h <;> simp_all
theorem ite?_eq {s : MStmt} {c : MExpr} {t e : List MStmt} (h : ite? s = some (c, t, e)) :
    s = .ite c t e := by unfold ite? at h; split at h <;> simp_all
theorem mstore?_eq {s : MStmt} {a b : MExpr} (h : mstore? s = some (a, b)) :
    s = .mstore a b := by unfold mstore? at h; split at h <;> simp_all
theorem requireError?_eq {s : MStmt} {c : MExpr} {n : String} {as : List MExpr}
    (h : requireError? s = some (c, n, as)) : s = .requireError c n as := by
  unfold requireError? at h; split at h <;> simp_all
theorem returnValues?_eq {s : MStmt} {es : List MExpr} (h : returnValues? s = some es) :
    s = .returnValues es := by unfold returnValues? at h; split at h <;> simp_all
theorem setStorage?_eq {s : MStmt} {f : String} {e : MExpr} (h : setStorage? s = some (f, e)) :
    s = .setStorage f e := by unfold setStorage? at h; split at h <;> simp_all
theorem setRaw?_eq {s : MStmt} {f : String} {i v : MExpr} (h : setRaw? s = some (f, i, v)) :
    s = .setStorageArrayElement f i v := by unfold setRaw? at h; split at h <;> simp_all
theorem isStop_eq {s : MStmt} (h : isStop s = true) : s = .stop := by
  unfold isStop at h; split at h <;> simp_all
theorem isRevertEmpty_eq {s : MStmt} (h : isRevertEmpty s = true) : s = .revertEmpty := by
  unfold isRevertEmpty at h; split at h <;> simp_all
theorem isPanicOverflow_eq {s : MStmt} (h : isPanicOverflow s = true) :
    s = .panic .arithmeticOverflow := by unfold isPanicOverflow at h; split at h <;> simp_all
theorem emit?_eq {s : MStmt} {n : String} {es : List MExpr} (h : emit? s = some (n, es)) :
    s = .emit n es := by unfold emit? at h; split at h <;> simp_all
theorem require?_eq {s : MStmt} {c : MExpr} {m : String} (h : require? s = some (c, m)) :
    s = .require c m := by unfold require? at h; split at h <;> simp_all
theorem assertIte?_eq {s : MStmt} {c : MExpr} (h : assertIte? s = some c) :
    s = .ite c [] [.panicCode (.literal 1)] := by unfold assertIte? at h; split at h <;> simp_all

end MSV

/-! ## SolidCore expressions and statements -/

namespace CV

def word? : CExpr → Option Nat | .word w => some w | _ => none
def var? : CExpr → Option String | .var x => some x | _ => none
def cleanup? : CExpr → Option (Nat × CExpr)
  | .castOp .uintCleanup n e => some (n, e) | _ => none
def immutable? : CExpr → Option String | .immutable n => some n | _ => none
def uintCast? : CExpr → Option (Nat × CExpr)
  | .castOp .uintCast n e => some (n, e) | _ => none
def enumConv? : CExpr → Option (Nat × CExpr)
  | .enumFromUInt k e => some (k, e) | _ => none
def ternaryW? : CExpr → Option (Nat × CExpr × CExpr)
  | .ternary (.word k) a b => some (k, a, b) | _ => none
def ternary? : CExpr → Option (CExpr × CExpr × CExpr)
  | .ternary c a b => some (c, a, b) | _ => none
def bitNot? : CExpr → Option CExpr | .unary .bitNot a => some a | _ => none
def binary? : CExpr → Option (BinaryOp × CExpr × CExpr)
  | .binary op a b => some (op, a, b) | _ => none
def index? : CExpr → Option (CExpr × CExpr) | .index b i => some (b, i) | _ => none
def storageRef? : CExpr → Option String
  | .storageRead .ref n [] => some n | _ => none
def isStorageRead : CExpr → Bool | .storageRead _ _ _ => true | _ => false

theorem word?_eq {e : CExpr} {w : Nat} (h : word? e = some w) : e = .word w := by
  unfold word? at h; split at h <;> simp_all
theorem var?_eq {e : CExpr} {x : String} (h : var? e = some x) : e = .var x := by
  unfold var? at h; split at h <;> simp_all
theorem cleanup?_eq {e : CExpr} {n : Nat} {a : CExpr} (h : cleanup? e = some (n, a)) :
    e = .castOp .uintCleanup n a := by unfold cleanup? at h; split at h <;> simp_all
theorem immutable?_eq {e : CExpr} {n : String} (h : immutable? e = some n) :
    e = .immutable n := by unfold immutable? at h; split at h <;> simp_all
theorem uintCast?_eq {e : CExpr} {n : Nat} {a : CExpr} (h : uintCast? e = some (n, a)) :
    e = .castOp .uintCast n a := by unfold uintCast? at h; split at h <;> simp_all
theorem enumConv?_eq {e : CExpr} {k : Nat} {a : CExpr} (h : enumConv? e = some (k, a)) :
    e = .enumFromUInt k a := by unfold enumConv? at h; split at h <;> simp_all
theorem ternaryW?_eq {e : CExpr} {k : Nat} {a b : CExpr} (h : ternaryW? e = some (k, a, b)) :
    e = .ternary (.word k) a b := by unfold ternaryW? at h; split at h <;> simp_all
theorem ternary?_eq {e c a b : CExpr} (h : ternary? e = some (c, a, b)) :
    e = .ternary c a b := by unfold ternary? at h; split at h <;> simp_all
theorem bitNot?_eq {e a : CExpr} (h : bitNot? e = some a) : e = .unary .bitNot a := by
  unfold bitNot? at h; split at h <;> simp_all
theorem binary?_eq {e : CExpr} {op : BinaryOp} {a b : CExpr} (h : binary? e = some (op, a, b)) :
    e = .binary op a b := by unfold binary? at h; split at h <;> simp_all
theorem index?_eq {e b i : CExpr} (h : index? e = some (b, i)) : e = .index b i := by
  unfold index? at h; split at h <;> simp_all
theorem storageRef?_eq {e : CExpr} {n : String} (h : storageRef? e = some n) :
    e = .storageRead .ref n [] := by unfold storageRef? at h; split at h <;> simp_all
theorem var?_none {e : CExpr} (h : var? e = none) : ∀ x, e = .var x → False := by
  intro x hx; subst hx; simp [var?] at h
theorem isStorageRead_false {e : CExpr} (h : isStorageRead e = false) :
    ∀ m n i, e ≠ .storageRead m n i := by
  intro m n i hx; subst hx; simp [isStorageRead] at h

def block? : CStmt → Option (List CStmt) | .block ss => some ss | _ => none
def isSkip : CStmt → Bool | .skip => true | _ => false
def assign? : CStmt → Option (LValue × CExpr) | .assign l e => some (l, e) | _ => none
def requireCustom? : CStmt → Option (CExpr × String × List CExpr)
  | .requireCustom c n as => some (c, n, as) | _ => none
def ifElse? : CStmt → Option (CExpr × CStmt × CStmt) | .ifElse c t e => some (c, t, e) | _ => none
def returnValues? : CStmt → Option (List CExpr) | .returnValues es => some es | _ => none
def emitEvent? : CStmt → Option (String × List CExpr) | .emitEvent n es => some (n, es) | _ => none
def revertError? : CStmt → Option (Option String) | .revertError r => some r | _ => none
def requireStmt? : CStmt → Option (CExpr × Option String)
  | .requireStmt c r => some (c, r) | _ => none
def assertStmt? : CStmt → Option CExpr | .assertStmt c => some c | _ => none

theorem emitEvent?_eq {s : CStmt} {n : String} {es : List CExpr} (h : emitEvent? s = some (n, es)) :
    s = .emitEvent n es := by unfold emitEvent? at h; split at h <;> simp_all
theorem revertError?_eq {s : CStmt} {r : Option String} (h : revertError? s = some r) :
    s = .revertError r := by unfold revertError? at h; split at h <;> simp_all
theorem requireStmt?_eq {s : CStmt} {c : CExpr} {r : Option String}
    (h : requireStmt? s = some (c, r)) : s = .requireStmt c r := by
  unfold requireStmt? at h; split at h <;> simp_all
theorem assertStmt?_eq {s : CStmt} {c : CExpr} (h : assertStmt? s = some c) :
    s = .assertStmt c := by unfold assertStmt? at h; split at h <;> simp_all

theorem block?_eq {s : CStmt} {ss : List CStmt} (h : block? s = some ss) : s = .block ss := by
  unfold block? at h; split at h <;> simp_all
theorem isSkip_eq {s : CStmt} (h : isSkip s = true) : s = .skip := by
  unfold isSkip at h; split at h <;> simp_all
theorem assign?_eq {s : CStmt} {l : LValue} {e : CExpr} (h : assign? s = some (l, e)) :
    s = .assign l e := by unfold assign? at h; split at h <;> simp_all
theorem requireCustom?_eq {s : CStmt} {c : CExpr} {n : String} {as : List CExpr}
    (h : requireCustom? s = some (c, n, as)) : s = .requireCustom c n as := by
  unfold requireCustom? at h; split at h <;> simp_all
theorem ifElse?_eq {s : CStmt} {c : CExpr} {t e : CStmt} (h : ifElse? s = some (c, t, e)) :
    s = .ifElse c t e := by unfold ifElse? at h; split at h <;> simp_all
theorem returnValues?_eq {s : CStmt} {es : List CExpr} (h : returnValues? s = some es) :
    s = .returnValues es := by unfold returnValues? at h; split at h <;> simp_all

end CV

end VeritySolidCore.Direct
