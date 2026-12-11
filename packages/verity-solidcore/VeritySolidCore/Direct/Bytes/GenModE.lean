import VeritySolidCore.Direct.Bytes.CertModE
import VeritySolidCore.Direct.Bytes.GenMod
import VeritySolidCore.Direct.Bytes.GenFnE

/-!
# Untrusted generator for `restricted` + external-call certificates (`GenModE`)

`genFnAE` splits a `restricted` function at the OpenZeppelin 5 modifier slice (just as `genFnA`
does in `GenMod.lean`), then runs `genStmtE` (`GenFnE.lean`) on the post-modifier body at static
free-memory cap `yulMemoryCallRangeLimit`. It is untrusted: `chkFnAE` checks what it produces.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Direct

/-- Untrusted generator for `DFnCertAE` (void and non-void `restricted` functions whose
    post-modifier body contains external calls). Validates its output with `chkFnAE`. -/
def genFnAE (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : Option DFnCertAE := do
  let (guards, _) := readPrologue body
  let gs := guards.getD []
  let params := genParamsA gs cfn
  let rest ← chkPrologue (some gs) true body
  let (_, (nMS, nMD, nCheck), post) ← ozModBody? cfn.body
  let noAlias := dedupStr (collectNoAliasStmt (st.P.storageFields.map (·.name))
    (st.P.immutableFields.map (·.name)) post)
  if cfn.returns.isEmpty then
    let k ← sliceEnd rest
    let ms := (rest.drop k).dropLast
    if ms.length > 160 || !ms.any hasAnyEcm || ms.any hasForEachM then none
    let deep := deepStmts 1000 ms
    let reqs := (deep.filterMap MSV.requireError?).map fun r =>
      (r.2.1, r.2.2.map fun a => ((params.find? fun l => MV.read? a == some l.m).map (·.bits)).getD 256)
    let extraErrs := reqs.filterMap fun (n, bs) =>
      if isErrorDeclAddr1 st.P n && bs != [160] then some (n, [160]) else none
    let reverts := (deep.filterMap MSV.requireError?).any fun r => MV.lit? r.1 == some 0
    let arrK := usesArrayKeccak deep
    let saSlots := if arrK then collectSmallArraySlots deep else []
    let A : DAssume := ⟨usesKeccak deep, reqs ++ extraErrs, reverts, emittedEvents st.evs deep, [],
      usesTime deep, false, false, arrK, saSlots⟩
    let S0 : DScope := { locals := params, smallArr := saSlots }
    let tryWith (na : List String) : Option DFnCertAE := do
      let bodyCert ← genStmtE 64 { st with checked := true } A na S0
        yulMemoryCallRangeLimit [] (.entry []) ms post
      let cert : DFnCertAE :=
        { guards := gs, slLen := k, nMS, nMD, nCheck, params, assume := A, noAlias := na, body := bodyCert }
      if chkFnAE st cert body cfn then some cert else none
    match tryWith noAlias with
    | some cert => some cert
    | none => if noAlias.isEmpty then none else tryWith []
  else
    let rets ← cfn.returns.mapM (fun b => retSolTyA? b.ty)
    let (preRets, rest1) := readPreRets (cfn.returns.map (·.name)) rest
    let k ← sliceEnd rest1
    let _ ← rest1.getLast? >>= MSV.returnValues?
    let ms := (rest1.drop k).dropLast
    if ms.length > 160 || !ms.any hasAnyEcm || ms.any hasForEachM then none
    let deep := deepStmts 1000 ms
    let reqs := (deep.filterMap MSV.requireError?).map fun r =>
      (r.2.1, r.2.2.map fun a => ((params.find? fun l => MV.read? a == some l.m).map (·.bits)).getD 256)
    let extraErrs := reqs.filterMap fun (n, bs) =>
      if isErrorDeclAddr1 st.P n && bs != [160] then some (n, [160]) else none
    let reverts := (deep.filterMap MSV.requireError?).any fun r => MV.lit? r.1 == some 0
    let arrK := usesArrayKeccak deep
    let saSlots := if arrK then collectSmallArraySlots deep else []
    let A : DAssume := ⟨usesKeccak deep, reqs ++ extraErrs, reverts, emittedEvents st.evs deep, [],
      usesTime deep, false, false, arrK, saSlots⟩
    let ls0 := params ++ preRets.map fun r => ⟨r, r, 1, false⟩
    let S0 := { namedScope ls0 cfn.returns with smallArr := saSlots }
    let tryWith (na : List String) : Option DFnCertAE := do
      let bodyCert ← genStmtE 64 { st with checked := true } A na S0
        yulMemoryCallRangeLimit [] (.entry (rets.map retSpec)) ms post
      let cert : DFnCertAE :=
        { guards := gs, slLen := k, nMS, nMD, nCheck, params, assume := A, noAlias := na,
          body := bodyCert, rets, preRets }
      if chkFnAE st cert body cfn then some cert else none
    match tryWith noAlias with
    | some cert => some cert
    | none => if noAlias.isEmpty then none else tryWith []

end VeritySolidCore.Direct.Bytes
