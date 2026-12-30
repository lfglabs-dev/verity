import Compiler.SolidityImport.YulBufferMcopy

set_option autoImplicit false

/-!
# Yul `mstore8` into a Modelled Byte Buffer (`Compiler.SolidityImport.YulByteStore`)

The model writes one byte with a read-modify-write of the memory word around it, so the write
is exact only where memory is modelled. A computed address is therefore admitted only when it is
proved to lie in `[data, data + size)` of a `bytes memory` / `string memory` buffer in scope
(#3290). `unprovedByteStoreSites` proves it by running the root's lowered statements forward over
abstract words:

* a word is a known constant or `⌊((s + k) mod 2^256) / d⌋` for a word `s` of known range;
* a comparison of such a word with a constant splits the state and narrows the range of `s` on each
  side, after separating the values of `s` for which `s + k` wraps from the others, so the length
  chosen by a digit-counting ladder and the number of divisions its writing loop performs stay
  related to the same `s`;
* a loop runs once from a state that forgets everything it assigns, which covers all its iterations.
  When that does not prove its sites, or a later site depends on what it assigns, a loop with a
  known count runs iteration by iteration instead.

Every other statement forgets what it assigns, and an unknown word is a fresh `s` of full range.
Dropping facts is always sound; a site that is not reached, or not proved in one reachable state,
is reported. Each site is proved for one buffer at a time, so the lengths of unrelated buffers never
multiply the states: a function may format any number of independent values. The work spent on one
root is bounded (`maxWork`); a site not proved by then is reported.
-/

namespace Compiler.CompilationModel.SolidityImport

open Lean (Json RBMap)
open Compiler.CompilationModel

/-- A lowered `mstore8` at a computed address: the statement `.mstore wordAddr _` writes the word
around the byte at `addr`, which must lie in one of `buffers` (data pointer, byte size). A site
without buffers is always refused. -/
structure ByteStoreSite where
  wordAddr : Expr
  addr : Expr
  buffers : List (Expr × Expr)
  node : Json
  file : String
  stack : List Nat

instance : Inhabited ByteStoreSite :=
  ⟨{ wordAddr := .literal 0, addr := .literal 0, buffers := [], node := .null, file := "",
     stack := [] }⟩

private def wordMod : Nat := 2 ^ 256

/-- Longest loop run iteration by iteration, and most states kept at once. Beyond either, the
analysis forgets instead. -/
private def maxLoopIterations : Nat := 1024
private def maxPathStates : Nat := 1024

/-- Statements run on one path, over all sites of a root, before the analysis gives up. -/
private def maxWork : Nat := 400000

/-- One proof attempt, over the work left for the root. It ends at the first write it cannot prove,
or when no work is left. -/
private abbrev Attempt := ExceptT Unit (StateM Nat)

/-- An abstract word over the symbols of its `PathState`: `n`, or `⌊((s + k) % 2^256) / d⌋` with
`0 < d`. -/
private inductive AbsWord where
  | const (n : Nat)
  | scaled (sym offset divisor : Nat)
  deriving BEq, Hashable, Inhabited

/-- One path: the known variables, and the range `[lo, hi]` of each symbol. A variable that is
absent has an unknown value. -/
private structure PathState where
  vars : RBMap String AbsWord compare := RBMap.empty
  ranges : RBMap Nat (Nat × Nat) compare := RBMap.empty
  next : Nat := 0

/-- Variable key of a parameter; no local name contains a space. -/
private def paramKey (name : String) : String := "param " ++ name

private def PathState.symRange (st : PathState) (s : Nat) : Nat × Nat :=
  st.ranges.find? s |>.getD (0, wordMod - 1)

/-- What `s + k` exceeds its value modulo `2^256` by, when that is the same over the whole range of
`s`: 0 if no sum wraps, `2^256` if all do. Offsets are below `2^256`, so a sum wraps once at most. -/
private def PathState.wrap? (st : PathState) (s k : Nat) : Option Nat :=
  let (lo, hi) := st.symRange s
  if hi + k < wordMod then some 0
  else if wordMod ≤ lo + k then some wordMod
  else none

private def PathState.range (st : PathState) : AbsWord → Nat × Nat
  | .const n => (n, n)
  | .scaled s k d =>
      let (lo, hi) := st.symRange s
      match st.wrap? s k with
      | some w => ((lo + k - w) / d, (hi + k - w) / d)
      | none => (0, (wordMod - 1) / d)

/-- A word known only to lie in `[lo, hi]`. -/
private def PathState.unknown (st : PathState) (hi : Nat := wordMod - 1) : PathState × AbsWord :=
  ({ st with ranges := st.ranges.insert st.next (0, hi), next := st.next + 1 }, .scaled st.next 0 1)

/-- A word whose range is a single value is that constant. -/
private def PathState.simplify (st : PathState) (w : AbsWord) : AbsWord :=
  let (lo, hi) := st.range w
  if lo == hi then .const lo else w

/-- Read a variable. An unknown one gets a symbol that later reads share. -/
private def PathState.read (st : PathState) (key : String) : PathState × AbsWord :=
  match st.vars.find? key with
  | some w => (st, st.simplify w)
  | none =>
      let (st1, w) := st.unknown
      ({ st1 with vars := st1.vars.insert key w }, w)

private def PathState.forget (st : PathState) (names : List String) : PathState :=
  { st with vars := names.foldl RBMap.erase st.vars }

private def PathState.narrow (st : PathState) (s lo hi : Nat) : Option PathState :=
  let (lo0, hi0) := st.symRange s
  let lo := max lo lo0
  let hi := min hi hi0
  if lo ≤ hi then some { st with ranges := st.ranges.insert s (lo, hi) } else none

/-- The states where `a < b` holds and where it fails, when no sum in `a` or `b` wraps for some
values only. `none`: not decided on that state. -/
private def splitLtUniform (st : PathState) (a b : AbsWord) : List (PathState × Option Bool) :=
  let (aLo, aHi) := st.range a
  let (bLo, bHi) := st.range b
  if aHi < bLo then [(st, some true)]
  else if bHi ≤ aLo then [(st, some false)]
  else match a, b with
    -- `⌊(s + k - w) / d⌋ < c ↔ s < c * d + w - k`; undecided, so `lo + k - w < c * d`.
    | .scaled s k d, .const c =>
        match st.wrap? s k with
        | none => [(st, none)]
        | some w =>
            ((st.narrow s 0 (c * d + w - k - 1)).toList.map (·, some true)) ++
              ((st.narrow s (c * d + w - k) (wordMod - 1)).toList.map (·, some false))
    -- `c < ⌊(s + k - w) / d⌋ ↔ (c + 1) * d + w - k ≤ s`; undecided, so `lo + k - w < (c + 1) * d`.
    | .const c, .scaled s k d =>
        match st.wrap? s k with
        | none => [(st, none)]
        | some w =>
            ((st.narrow s ((c + 1) * d + w - k) (wordMod - 1)).toList.map (·, some true)) ++
              ((st.narrow s 0 ((c + 1) * d + w - k - 1)).toList.map (·, some false))
    | _, _ => [(st, none)]

/-- The values of `s` for which the word's sum does not wrap, and those for which it does. -/
private def splitWrap (st : PathState) : AbsWord → List PathState
  | .const _ => [st]
  | .scaled s k _ =>
      if (st.wrap? s k).isSome then [st] else
      (st.narrow s 0 (wordMod - k - 1)).toList ++ (st.narrow s (wordMod - k) (wordMod - 1)).toList

/-- The states where `a < b` holds and where it fails. `none`: not decided on that state. Only a
comparison with a constant is worth separating the wrapping values. -/
private def splitLt (st : PathState) (a b : AbsWord) : List (PathState × Option Bool) :=
  match a, b with
  | .scaled .., .const _ => (splitWrap st a).flatMap (splitLtUniform · a b)
  | .const _, .scaled .. => (splitWrap st b).flatMap (splitLtUniform · a b)
  | _, _ => splitLtUniform st a b

private def boolResult : PathState × Option Bool → PathState × AbsWord
  | (st, some b) => (st, .const (if b then 1 else 0))
  | (st, none) => st.unknown 1

/-- Whether a word is nonzero, on each state it splits into. -/
private def splitNonzero (st : PathState) (w : AbsWord) : List (PathState × Option Bool) :=
  splitLt st (.const 0) w

private def constBinary? (e : Expr) (a b : Nat) : Option Nat :=
  match e with
  | .add _ _ => some ((a + b) % wordMod)
  | .sub _ _ => some ((a + (wordMod - b)) % wordMod)
  | .mul _ _ => some (a * b % wordMod)
  | .div _ _ => some (if b == 0 then 0 else a / b)
  | .mod _ _ => some (if b == 0 then 0 else a % b)
  | .bitAnd _ _ => some (Nat.land a b)
  | .bitOr _ _ => some (Nat.lor a b)
  | .shl _ _ => some (if a < 256 then b * 2 ^ a % wordMod else 0)
  | .shr _ _ => some (if a < 256 then b / 2 ^ a else 0)
  | _ => none

/-- `w + k` modulo `2^256` for a word that is a symbol plus a constant. -/
private def shift? (w : AbsWord) (k : Nat) : Option AbsWord :=
  match w with
  | .scaled s j 1 => some (.scaled s ((j + k) % wordMod) 1)
  | _ => none

/-- `x / d`, for `0 < d`: `⌊⌊x / c⌋ / d⌋ = ⌊x / (c * d)⌋`. -/
private def divide? (w : AbsWord) (d : Nat) : Option AbsWord :=
  match w with
  | .scaled s k c => some (.scaled s k (c * d))
  | _ => none

private def binaryWord (st : PathState) (e : Expr) (a b : AbsWord) : PathState × AbsWord :=
  let known? : Option AbsWord := match e, a, b with
    | _, .const x, .const y => (constBinary? e x y).map .const
    | .add _ _, w, .const k | .add _ _, .const k, w => shift? w k
    | .sub _ _, w, .const k => shift? w (wordMod - k)
    | .div _ _, w, .const d => if d == 0 then some (.const 0) else divide? w d
    | .shr _ _, .const k, w => if k < 256 then divide? w (2 ^ k) else some (.const 0)
    -- `w & (2^n - 1) = w` when `w < 2^n`.
    | .bitAnd _ _, w, .const m | .bitAnd _ _, .const m, w =>
        if Nat.land m (m + 1) == 0 && (st.range w).2 ≤ m then some w else none
    | _, _, _ => none
  match known?, e, b, a with
  | some w, _, _, _ => (st, st.simplify w)
  | none, .bitAnd _ _, .const m, _ | none, .bitAnd _ _, _, .const m => st.unknown m
  | none, _, _, _ => st.unknown

/-- The value of `e` on every path it splits `st` into, unknown when these are too many. -/
private partial def evalPaths (st : PathState) (e : Expr) : List (PathState × AbsWord) :=
  let both (a b : Expr) (f : PathState → AbsWord → AbsWord → List (PathState × AbsWord)) :=
    let paths := (evalPaths st a).flatMap fun (st1, x) => (evalPaths st1 b).flatMap fun (st2, y) =>
      f st2 (st2.simplify x) y
    if paths.length > maxPathStates then [st.unknown] else paths
  let less (a b : Expr) := both a b fun s x y => (splitLt s x y).map boolResult
  let negated (rs : List (PathState × Option Bool)) :=
    rs.map fun (s, r) => boolResult (s, r.map (!·))
  match e with
  | .literal n => [(st, .const (n % wordMod))]
  | .localVar v => [st.read v]
  | .param v => [st.read (paramKey v)]
  | .lt a b => less a b
  | .gt a b => both a b fun s x y => (splitLt s y x).map boolResult
  | .ge a b => both a b fun s x y => negated (splitLt s x y)
  | .le a b => both a b fun s x y => negated (splitLt s y x)
  | .eq a b => both a b fun s x y =>
      match x, y with
      | .const m, .const n => [(s, .const (if m == n then 1 else 0))]
      | w, .const 0 | .const 0, w => negated (splitNonzero s w)
      | _, _ => [s.unknown 1]
  | .logicalNot a => (evalPaths st a).flatMap fun (s, x) => negated (splitNonzero s x)
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .bitAnd a b | .bitOr a b
  | .shl a b | .shr a b => both a b fun s x y => [binaryWord s e x y]
  | _ => [st.unknown]

/-- Variables `e` reads, parameters under `paramKey`. -/
private partial def exprVars (e : Expr) : List String :=
  match e with
  | .localVar v => [v]
  | .param v => [paramKey v]
  | e => e.children.flatMap exprVars

private def siteAt (sites : Array ByteStoreSite) (s : Stmt) : List Nat :=
  match s with
  | .mstore a _ => (List.range sites.size).filter fun i => exprStructEq a sites[i]!.wordAddr
  | _ => []

private abbrev Names := Std.HashSet String

private def addNames (names : Names) (more : List String) : Names :=
  more.foldl (·.insert ·) names

/-- A statement with what the interpreter asks about it, computed once per root. -/
private inductive Step where
  | mk (stmt : Stmt) (sites : List Nat) (assigned : List String) (entry keep : Names)
      (blocks : List (List Step))

private instance : Inhabited Step := ⟨.mk .stop [] [] {} {} []⟩

/-- Sites in the statements the interpreter enters below this one. -/
private def Step.sites : Step → List Nat | .mk _ s _ _ _ _ => s
private def Step.assigned : Step → List String | .mk _ _ a _ _ _ => a
/-- Variables a later site depends on, before and after the statement. -/
private def Step.entry : Step → Names | .mk _ _ _ e _ _ => e
private def Step.keep : Step → Names | .mk _ _ _ _ k _ => k
/-- Whether running the statement can matter to a site. -/
private def Step.matters (s : Step) : Bool :=
  !s.sites.isEmpty || s.assigned.any s.keep.contains

mutual
  /-- Backward liveness from the sites: `live` holds what is needed after `s`. A variable that is
  wrongly left out only loses facts. -/
  private partial def annotate (sites : Array ByteStoreSite) (live : Names) (s : Stmt) : Step :=
    let assigned := stmtAssignedNames s
    let block (here : List Nat) (entry : Names) (blocks : List (List Step)) : Step :=
      .mk s (here ++ blocks.flatMap (·.flatMap Step.sites)) assigned entry live blocks
    let matter (b : List Step) := b.any fun s => !s.sites.isEmpty || s.assigned.any live.contains
    match s with
    | .letVar v e | .assignVar v e =>
        block [] (if live.contains v then addNames (live.erase v) (exprVars e) else live) []
    | .ite c yes no =>
        let (yes, liveYes) := annotateList sites live yes
        let (no, liveNo) := annotateList sites live no
        if matter yes || matter no then
          block [] (addNames liveYes (liveNo.toList ++ exprVars c)) [yes, no]
        else block [] live [yes, no]
    | .unsafeBlock _ body =>
        let (body, entry) := annotateList sites live body
        block [] entry [body]
    | .forEach v count body => loop s assigned live v (exprVars count) [] body
    | .forEachWhile v count guard body =>
        loop s assigned live v (exprVars count) (exprVars guard) body
    | s =>
        let here := siteAt sites s
        block here (here.foldl (init := live) fun acc i =>
          let site := sites[i]!
          addNames acc (exprVars site.addr ++
            site.buffers.flatMap fun (p, n) => exprVars p ++ exprVars n)) []
  where
    /-- The body is annotated against what it needs itself on its next iteration. -/
    loop (s : Stmt) (assigned : List String) (live : Names) (v : String)
        (count guard : List String) (body : List Stmt) : Step := Id.run do
      let mut head := addNames live guard
      let mut (steps, entry) := annotateList sites head body
      while entry.toList.any (!head.contains ·) do
        head := addNames head entry.toList
        (steps, entry) := annotateList sites head body
      let inner := steps.flatMap Step.sites
      -- A loop that no site depends on needs nothing, its count included.
      if inner.isEmpty && !assigned.any live.contains then
        return .mk s [] assigned live live [[.mk s [] [] {} {} []], steps]
      let index := if entry.contains v || guard.contains v then [v] else []
      return .mk s inner assigned (addNames (head.erase v) count) live
        [[.mk s [] index head head []], steps]

  private partial def annotateList (sites : Array ByteStoreSite) (live : Names) :
      List Stmt → List Step × Names
    | [] => ([], live)
    | s :: rest =>
        let (rest, live) := annotateList sites live rest
        let step := annotate sites live s
        (step :: rest, step.entry)
end

/-- Keep only the variables in `needed` and number their symbols canonically, so that paths which
differ only in what no later site depends on become equal. -/
private def PathState.project (st : PathState) (needed : Names) : PathState := Id.run do
  let mut out : PathState := {}
  let mut renamed : RBMap Nat Nat compare := RBMap.empty
  for (v, w0) in st.vars.toList do
    if needed.contains v then
      let w := st.simplify w0
      let sym? := match w with
        | .const _ => none
        | .scaled s _ _ => some s
      if let some s := sym? then
        unless renamed.contains s do
          renamed := renamed.insert s out.next
          out := { out with ranges := out.ranges.insert out.next (st.symRange s)
                            next := out.next + 1 }
      let to (s : Nat) := renamed.find? s |>.getD 0
      let w' := match w with
        | .const n => .const n
        | .scaled s k d => .scaled (to s) k d
      out := { out with vars := out.vars.insert v w' }
  return out

/-- Everything a projected path knows, for comparing paths. -/
private abbrev PathFacts := List (String × AbsWord) × List (Nat × Nat × Nat)

private def PathState.facts (st : PathState) : PathFacts :=
  (st.vars.toList, st.ranges.toList)

/-- Project, merge equal paths, and forget everything when too many remain. -/
private def mergePaths (needed : Names) (sts : List PathState) : List PathState :=
  let start : Array PathState × Std.HashSet PathFacts := (#[], {})
  let (merged, _) := sts.foldl (init := start) fun (acc, seen) st =>
    let p := st.project needed
    let facts := p.facts
    if seen.contains facts then (acc, seen) else (acc.push p, seen.insert facts)
  if merged.size > maxPathStates then [{}] else merged.toList

/-- `addr` lies in `[pointer, pointer + size)` of one of the site's buffers. The allocation that
created the buffer already bounds `pointer + size`, so equal symbols compare exactly. -/
private def siteProved (site : ByteStoreSite) (st : PathState) : Bool :=
  let split? (w : AbsWord) : Option (Nat × Nat) := match w with
    | .scaled s k 1 => some (s, k)
    | _ => none
  (evalPaths st site.addr).all fun (st1, addr) => site.buffers.any fun (pointer, size) =>
    (evalPaths st1 pointer).all fun (st2, base) => (evalPaths st2 size).all fun (st3, n) =>
      match split? addr, split? base with
      | some (s, k), some (s', k') =>
          s == s' && (k + (wordMod - k')) % wordMod < min (st3.range n).1 (2 ^ 64)
      | _, _ => false

private def endsFrame : Stmt → Bool
  | .revertEmpty | .revertReturndata | .revertMemory _ _ | .revertError _ _ | .panicCode _
  | .panic _ | .return _ | .returnValues _ | .returnArray _ | .returnBytes _
  | .returnStorageWords _ | .returnCodeData _ | .stop => true
  | .require (.literal 0) _ | .requireError (.literal 0) _ _ => true
  | _ => false

/-- The number of iterations to run one by one, `none` when it is unknown or too large. -/
private def knownCount? : AbsWord → Option Nat
  | .const n => if n ≤ maxLoopIterations then some n else none
  | _ => none

mutual
  /-- Run a statement on every path. `once` lets a loop be proved by a single pass, which keeps
  nothing it learns about the state after it. -/
  private partial def runStep (once : Bool) (sites : Array ByteStoreSite) (sts : List PathState)
      (step : Step) : Attempt (List PathState) := do
    let .mk s here assigned _ keep blocks := step
    if endsFrame s then return []
    if !step.matters then return sts.map (·.forget assigned)
    if (← get) < sts.length then
      set 0
      throw ()
    modify (· - sts.length)
    match s, blocks with
    | .letVar v e, _ | .assignVar v e, _ =>
        return sts.flatMap fun st => (evalPaths st e).map fun (st1, w) =>
          { st1 with vars := st1.vars.insert v w }
    | .mstore _ _, _ =>
        unless here.all fun i => sts.all (siteProved sites[i]!) do throw ()
        return sts
    | .ite c _ _, [yes, no] =>
        let arms := sts.flatMap fun st => (evalPaths st c).flatMap fun (st1, w) =>
          splitNonzero st1 w
        let yesOut ← runSteps once sites
          (arms.filterMap fun (st, r) => if r == some false then none else some st) yes
        let noOut ← runSteps once sites
          (arms.filterMap fun (st, r) => if r == some true then none else some st) no
        return yesOut ++ noOut
    | .unsafeBlock _ _, [body] => runSteps once sites sts body
    | .forEach v count _, [[head], body] =>
        runLoop once sites sts v count none head body assigned keep
    | .forEachWhile v count guard _, [[head], body] =>
        runLoop once sites sts v count (some guard) head body assigned keep
    | _, _ =>
        unless here.isEmpty do throw ()
        return sts.map (·.forget assigned)

  private partial def runSteps (once : Bool) (sites : Array ByteStoreSite) (sts : List PathState) :
      List Step → Attempt (List PathState)
    | [] => return sts
    | s :: rest => do
        let sts1 ← runStep once sites sts s
        runSteps once sites
          (if sts1.length > sts.length then mergePaths s.keep sts1 else sts1) rest

  /-- `head` carries what an iteration needs from the previous one, and the index if it is
  read. -/
  private partial def runLoop (once : Bool) (sites : Array ByteStoreSite) (sts : List PathState)
      (v : String) (count : Expr) (guard? : Option Expr) (head : Step) (body : List Step)
      (assigned : List String) (keep : Names) : Attempt (List PathState) := do
    let needed := head.keep
    let iterate (sts : List PathState) : Attempt (List PathState) := do
      return mergePaths needed ((← runSteps once sites sts body).map (·.forget [v]))
    if once && !assigned.any keep.contains then
      -- Every iteration starts in one of these states.
      let anywhere := sts.map (·.forget assigned)
      let proved ← tryCatch (do discard <| iterate (mergePaths needed anywhere); return true)
        fun _ => return false
      if proved then return mergePaths keep anywhere
    let mut out : List PathState := []
    for st in sts do
      for (st0, n) in evalPaths st count do
        let some n := knownCount? n
          | let anywhere := st0.forget assigned
            discard <| iterate [anywhere]
            out := anywhere :: out
            continue
        let mut cur := [st0]
        let mut entered : Std.HashSet PathFacts := {}
        for i in [0:n] do
          cur := cur.map fun s => { s with vars := s.vars.insert v (.const i) }
          if let some guard := guard? then
            let checked := cur.flatMap fun s => (evalPaths s guard).flatMap fun (s1, w) =>
              splitNonzero s1 w
            out := (checked.filterMap fun (s, r) =>
              if r == some true then none else some (s.forget [v])) ++ out
            cur := checked.filterMap fun (s, r) => if r == some false then none else some s
          if cur.isEmpty then break
          cur ← iterate cur
          if head.assigned.isEmpty && guard?.isNone then
            -- Without the index every iteration does the same, so a path the body maps to itself,
            -- as after a `break`, is still there when the loop ends.
            let mut moving : List PathState := []
            for s in cur do
              -- Only a path that entered an earlier iteration may run again: for any other, this
              -- would be an iteration the loop does not have.
              let mut still := false
              if entered.contains s.facts then
                still := (← iterate [s]).map (·.facts) == [s.facts]
              if still then out := s :: out else moving := s :: moving
            entered := cur.foldl (fun seen s => seen.insert s.facts) entered
            cur := moving
        out := cur ++ out
    return mergePaths keep out
end

/-- Whether every reachable `mstore8` of `site` is proved to lie in this one buffer. Only what this
address and this buffer depend on is tracked. -/
private def staysInBuffer (stmts : List Stmt) (site : ByteStoreSite) (buffer : Expr × Expr) :
    StateM Nat Bool := do
  let sites := #[{ site with buffers := [buffer] }]
  let (steps, _) := annotateList sites {} stmts
  if (steps.flatMap Step.sites).isEmpty then return false
  let proved (once : Bool) : StateM Nat Bool :=
    return (← (runSteps once sites [{}] steps).run).isOk
  proved true <||> proved false

/-- The `mstore8` sites whose byte is not proved to lie in one of their buffers, over the root's
complete lowered body. The buffer must be the same on every path. The latest one is tried first: it
is usually the one being written. -/
def unprovedByteStoreSites (stmts : List Stmt) (sites : Array ByteStoreSite) :
    Array ByteStoreSite :=
  let run : StateM Nat (Array ByteStoreSite) := sites.filterM fun site =>
    return !(← site.buffers.reverse.anyM (staysInBuffer stmts site))
  (run.run maxWork).1

end Compiler.CompilationModel.SolidityImport
