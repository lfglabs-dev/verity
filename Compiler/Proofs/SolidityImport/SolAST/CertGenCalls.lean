import Compiler.Proofs.SolidityImport.SolAST.CertGen
import Compiler.Proofs.SolidityImport.SolAST.CallFn

set_option autoImplicit false

/-!
# Certificate generation for bodies with external calls (untrusted)

Splits a SolAST body at its `extCall` statements and the model body at its typed `staticcall`
transports, finds the operand prelude of each call by search, and matches the call-free
segments with `CertGen.matchStmtList`. Its output is checked by `verifySegFnCert`.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.CertGenCalls

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.SolAST.CertGen
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CallLayer
open Compiler.Proofs.SolidityImport.SolAST.CallFn
open Compiler.Proofs.SolidityImport.SolAST.ExtCall

def isExtCallStmt : SolStmt → Bool
  | .extCall .. => true
  | _ => false

/-- The first typed static call transport of a model slice: position and result variable. -/
def firstStaticCall (vs : List Stmt) : Option (Nat × Compiler.ECM.ExternalCallModule ×
    List Expr × String) :=
  (vs.zipIdx).findSome? fun (s, i) =>
    match s with
    | .ecm mod margs =>
        match mod.byteTransport with
        | some (.staticUint256 r _ _) => some (i, mod, margs, r)
        | _ => none
    | _ => none

/-- Segment a body; `fuel` bounds the recursion on the number of calls. -/
def genSegs (fuel : Nat) (c : SolContract) (st : CertMatchState) (ss : List SolStmt)
    (vs : List Stmt) : Option (List CallSeg) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let mfuel := 4 * (countSolStmtListNodes ss + vs.length) + 128
      match ss.findIdx? isExtCallStmt with
      | none => (matchStmtList mfuel c st ss vs).map fun (cert, _) =>
          [.plain ss.length vs.length cert]
      | some i =>
          match ss[i]? with
          | some (.extCall [out] spec target args) =>
              match spec.retTys, firstStaticCall vs with
              | [ty], some (e, _, margs, r) =>
                  match staticWordTail r ty with
                  | some tail =>
                      (List.range (e + 1)).findSome? fun L =>
                        let vPlain := vs.take (e - L)
                        let vPrel := (vs.drop (e - L)).take L
                        do
                          let (pCert, st1) ← matchStmtList mfuel c st (ss.take i) vPlain
                          let argCerts ← matchExprListSlices mfuel c st1 (target :: args) vPrel margs
                          let st2 := { st1 with localMap := st1.localMap.insert out r }
                          let rest ← genSegs fuel' c st2 (ss.drop (i + 1))
                            (vs.drop (e + 1 + tail.length))
                          pure (.plain i vPlain.length pCert ::
                            .staticWord (L + 1 + tail.length) ⟨argCerts, r⟩ :: rest)
                  | none => none
              | _, _ => none
          | _ => none

/-- Generate a `SegFnCert` for a function with typed external calls. -/
def generateSegFnCert (c : SolContract) (model : CompilationModel) (fn : SolFunction)
    (vSpec : FunctionSpec) (rawStorageField : String) : Except String SegFnCert := do
  let vParams := vSpec.bindingParams
  let (hasGuard, guardStripped) := stripNonpayableGuard fn.isPayable vSpec.body
  let callvalueInDispatcher := !fn.isPayable && !hasGuard && !vSpec.isPayable
  let core := CertChecker.stripEntryPrologue fn.params guardStripped
  let paramBindings : List (String × String) :=
    (fn.params.zip vParams).filterMap fun (sp, vp) =>
      if sp.name.isEmpty then none else some (sp.name, vp.name)
  let initSt : CertMatchState :=
    { localMap := paramBindings.foldl (fun m (sn, vn) => m.insert sn vn) {}
      rawStorageField := rawStorageField }
  let evalFuel := max 64 (countSolStmtListNodes fn.body * 2 + 32)
  let base : FnCert :=
    { fnName := fn.name, fuel := evalFuel, rawStorageField := rawStorageField
      hasNonpayableGuard := hasGuard, callvalueInDispatcher := callvalueInDispatcher
      entryPrologue := true, paramBindings := paramBindings, bodyCert := .nil }
  let nCalls := (fn.body.filter isExtCallStmt).length + 1
  let tryCore (vs : List Stmt) : Option SegFnCert :=
    (genSegs nCalls c initSt fn.body vs).bind fun segs =>
      let sfc : SegFnCert := { base, segs }
      if verifySegFnCert c model sfc then some sfc else none
  match tryCore core with
  | some sfc => .ok sfc
  | none =>
      match (if fn.returns.isEmpty && endsWithStop core then tryCore core.dropLast else none) with
      | some sfc => .ok sfc
      | none => .error s!"no checked segmented certificate for '{fn.name}'"

/-- `generateContractCert`, with functions whose body calls out certified as `SegFnCert`s. -/
def generateContractCertX (c : SolContract) (model : CompilationModel) :
    ContractCertX × List (String × String) :=
  let (base, diags) := generateContractCert c model
  let rawField := "_verity_raw_storage"
  let (segs, diags') := diags.foldl (init := ([], [])) fun (sAcc, dAcc) (name, msg) =>
    match c.findFn? name, model.functions.find? (·.name == name) with
    | some fn, some vSpec =>
        if fn.body.any isExtCallStmt then
          match generateSegFnCert c model fn vSpec rawField with
          | .ok sfc => (sAcc ++ [sfc], dAcc)
          | .error m => (sAcc, dAcc ++ [(name, m)])
        else (sAcc, dAcc ++ [(name, msg)])
    | _, _ => (sAcc, dAcc ++ [(name, msg)])
  -- Keep only the call-free certificates that check, as the contract check needs all of them.
  let base' := { base with fnCerts := base.fnCerts.filter (verifyFnCert c model) }
  ({ base := base', segCerts := segs }, diags')

private def qStr (s : String) : String := "\"" ++ s ++ "\""

private def renderSeg : CallSeg → String
  | .plain nS nM cert =>
      s!"(.plain {nS} {nM}\n{renderStmtCertCode "          " cert})"
  | .staticWord nM cc =>
      s!"(.staticWord {nM} \{ argCerts := {renderExprCertListCode cc.argCerts}, resultVar := {qStr cc.resultVar} })"

/-- `ContractCertX` as Lean source. -/
def renderContractCertXLean (cert : ContractCertX) (defName : String) : String :=
  let fcs := cert.base.fnCerts.map (renderFnCertCode · "      ")
  let scs := cert.segCerts.map fun sfc =>
    s!"      \{ base :=\n{renderFnCertCode sfc.base "          "}\n        segs := [\n" ++
      String.intercalate ",\n" (sfc.segs.map fun sg => "          " ++ renderSeg sg) ++ "\n        ] }"
  String.intercalate "\n"
    [ s!"def {defName} : CallFn.ContractCertX :="
    , s!"  \{ base :="
    , s!"    \{ contractName := {qStr cert.base.contractName}"
    , s!"      solcVersion := {qStr cert.base.solcVersion}"
    , s!"      fnCerts := [\n{String.intercalate ",\n" fcs}\n      ] }"
    , s!"    segCerts := [\n{String.intercalate ",\n" scs}\n    ] }" ]

end Compiler.Proofs.SolidityImport.SolAST.CertGenCalls
