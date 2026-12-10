import VeritySolidCore.Direct.Bytes.CertMod
import VeritySolidCore.Direct.Gen

/-!
# The untrusted generator for `restricted` entry points (`GenMod`)

`genFnA` reads the importer's prologue guards, optional pre-slice named-return initialisers
(`letVar r 0`), finds the end of the model's `restricted` modifier slice (the statement after
`!immediate` is bound: the branch on it), reads SolidCore's `restricted` body (`ozModBody?`),
and runs the body generator (`genStmt` / `genList` + `genArgs`) on the post-modifier body
(void, named-return fall-through, or captured `returnValues`). It is untrusted: `chkFnA` checks
what it produces.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Direct

/-- The modifier's `let t := !immediate` binding. -/
def isImmNot : MStmt → Bool
  | .letVar _ (.logicalNot (.localVar "immediate_1")) => true
  | _ => false

/-- The length of the model's modifier slice: up to the branch on `!immediate`. -/
def sliceEnd (rest : List MStmt) : Option Nat :=
  (rest.findIdx? isImmNot).map (· + 2)

/-- The parameter links (`bool` at width 1, `address` at 160, else the guard's width or 256). -/
def genParamsA (gs : List (Nat × Nat)) (cfn : FunctionDef) : List LocalLink :=
  (List.range cfn.params.length).zip cfn.params |>.map fun ip =>
    let bits := match gs.find? (·.1 == ip.1) with
      | some g => g.2
      | none => if tyEqB ip.2.ty .address then 160 else if tyEqB ip.2.ty .bool then 1 else 256
    ⟨ip.2.name, ip.2.name, bits, false⟩

/-- Map a SolidCore return `Ty` to a `SolType` for `DFnCertA.rets`. -/
def retSolTyA? : Ty → Option SolType
  | .uint256 => some (.uintN 256)
  | .address => some .address
  | .bool => some .bool
  | .fixedBytes n => if 1 ≤ n ∧ n ≤ 32 then some (.bytesN n) else none
  | _ => none

/-- Strip leading `letVar r (literal 0)` named-return initialisers before the modifier slice. -/
def readPreRets (retNames : List String) : List MStmt → List String × List MStmt
  | .letVar x (.literal 0) :: rest =>
      if retNames.contains x then
        let (rs, tail) := readPreRets retNames rest
        (x :: rs, tail)
      else ([], .letVar x (.literal 0) :: rest)
  | ms => ([], ms)

/-- The void post-modifier body certificate: `captureReturn [] inner` certified by `captureVoid`,
    otherwise the statement itself in entry mode. -/
def genPostA (st : DStatic) (A : DAssume) (params : List LocalLink) (ms : List MStmt)
    (post : SolidCore.Solidity.Source.Stmt) : Option StC :=
  let S0 : DScope := { locals := params, smallArr := A.smallArraySlots }
  match CV.captureReturn? post with
  | some ([], inner) => do
      let (b, _, _) ← genStmt 128 { st with checked := true } A S0 .calleeVoid ms inner
      let c := StC.captureVoid b
      match chkStmt { st with checked := true } A S0 (.entry []) c ms post with
      | some _ => some c
      | none => none
  | _ =>
      (genStmt 128 { st with checked := true } A S0 (.entry []) ms post).map (·.1)

/-- Try generating a captured-`returnValues` certificate for `captureReturn ts (block (pref ++ [returnValues ces]))`. -/
def genPostCaptureRetA (st : DStatic) (A : DAssume) (S0 : DScope) (ms : List MStmt)
    (es : List MExpr) (post : SolidCore.Solidity.Source.Stmt) :
    Option (LC × Nat × List (Nat × ECert)) := do
  let (_, .block ss) ← CV.captureReturn? post | none
  let ces ← ss.getLast? >>= CV.returnValues?
  let (prefC, n1, _) ← genList 128 { st with checked := true } A S0 .calleeVoid ms ss.dropLast
  let o1 ← chkList { st with checked := true } A S0 (.callee []) prefC (ms.take n1) ss.dropLast
  let retCs ← genArgs { st with checked := true } A o1.S (ms.drop n1) es ces
  some (prefC, n1, retCs)

/-- Try generating a named-return fall-through certificate for `captureReturn ts inner`. -/
def genPostNamedA (st : DStatic) (A : DAssume) (S0 : DScope) (specs : List (Nat × Nat))
    (ms : List MStmt) (post : SolidCore.Solidity.Source.Stmt) : Option StC :=
  match CV.captureReturn? post with
  | some (_, inner) => do
      let (b, _, _) ← genStmt 128 { st with checked := true } A S0 .calleeVoid ms inner
      let c := StC.captureVoid b
      match chkStmt { st with checked := true } A S0 (.entry specs) c ms post with
      | some _ => some c
      | none => none
  | none =>
      (genStmt 128 { st with checked := true } A S0 (.entry specs) ms post).map (·.1)

/-- **The generator** (void and non-void `restricted` entry points). -/
def genFnA (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : Option DFnCertA := do
  let (guards, _) := readPrologue body
  let gs := guards.getD []
  let params := genParamsA gs cfn
  let rest ← chkPrologue (some gs) true body
  let (_, (nMS, nMD, nCheck), post) ← ozModBody? cfn.body
  if cfn.returns.isEmpty then
    let k ← sliceEnd rest
    let ms := (rest.drop k).dropLast
    let deep := deepStmts 1000 ms
    let reqs := (deep.filterMap MSV.requireError?).map fun r =>
      (r.2.1, r.2.2.map fun a => ((params.find? fun l => MV.read? a == some l.m).map (·.bits)).getD 256)
    let reverts := (deep.filterMap MSV.requireError?).any fun r => MV.lit? r.1 == some 0
    let arrK := usesArrayKeccak deep
    let saSlots := if arrK then collectSmallArraySlots deep else []
    let A : DAssume := ⟨usesKeccak deep, reqs, reverts, emittedEvents st.evs deep, [],
      usesTime deep, false, false, arrK, saSlots⟩
    let b ← genPostA st A params ms post
    pure { guards := gs, slLen := k, nMS, nMD, nCheck, params, assume := A, body := b }
  else
    let rets ← cfn.returns.mapM (fun b => retSolTyA? b.ty)
    let (preRets, rest1) := readPreRets (cfn.returns.map (·.name)) rest
    let k ← sliceEnd rest1
    let es ← rest1.getLast? >>= MSV.returnValues?
    let ms := (rest1.drop k).dropLast
    let deep := deepStmts 1000 ms
    let reqs := (deep.filterMap MSV.requireError?).map fun r =>
      (r.2.1, r.2.2.map fun a => ((params.find? fun l => MV.read? a == some l.m).map (·.bits)).getD 256)
    let reverts := (deep.filterMap MSV.requireError?).any fun r => MV.lit? r.1 == some 0
    let arrK := usesArrayKeccak deep
    let saSlots := if arrK then collectSmallArraySlots deep else []
    let A : DAssume := ⟨usesKeccak deep, reqs, reverts, emittedEvents st.evs deep, [],
      usesTime deep, false, false, arrK, saSlots⟩
    let ls0 := params ++ preRets.map fun r => ⟨r, r, 1, false⟩
    let S0 := { namedScope ls0 cfn.returns with smallArr := saSlots }
    match genPostCaptureRetA st A S0 ms es post with
    | some rb =>
        let cert : DFnCertA :=
          { guards := gs, slLen := k, nMS := nMS, nMD := nMD, nCheck := nCheck,
            params := params, assume := A, body := .skip, rets := rets,
            preRets := preRets, retBody := some rb }
        if chkFnA st cert body cfn then some cert else none
    | none =>
        let b ← genPostNamedA st A S0 (rets.map retSpec) ms post
        let cert : DFnCertA :=
          { guards := gs, slLen := k, nMS := nMS, nMD := nMD, nCheck := nCheck,
            params := params, assume := A, body := b, rets := rets,
            preRets := preRets, retBody := none }
        if chkFnA st cert body cfn then some cert else none

end VeritySolidCore.Direct.Bytes
