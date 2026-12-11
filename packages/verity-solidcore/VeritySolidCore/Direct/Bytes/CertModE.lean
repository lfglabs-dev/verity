import VeritySolidCore.Direct.Bytes.CertMod
import VeritySolidCore.Direct.Bytes.CertFnE

/-!
# Environment-relative certificates for `restricted` entry points (`CertModE`)

A `DFnCertAE` certifies an external function guarded by OpenZeppelin 5's `restricted` modifier
whose post-modifier body may perform external calls (`StCA`). It composes the proved modifier
soundness (`ozModSlice_modAgrees` + `restricted_agrees_postE`) with the environment-relative
body checker (`chkStmtE` at static free-memory cap `yulMemoryCallRangeLimit`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-- A certificate for a `restricted` entry point whose post-modifier body uses `StCA`. -/
structure DFnCertAE where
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
  /-- SolidCore locals tracked as non-storage-aliases across external calls -/
  noAlias : List String := []
  /-- the post-modifier body certificate (`StCA`) -/
  body : StCA
  /-- return types (`[]` = void) -/
  rets : List SolType := []
  /-- named-return `letVar r (literal 0)` statements before the modifier slice -/
  preRets : List String := []
  deriving Repr

/-- The model body after the entry prologue. -/
def DFnCertAE.rest (c : DFnCertAE) (body : List MStmt) : List MStmt :=
  body.drop (prologueOf (some c.guards) true).length

/-- The model's modifier slice (after any pre-slice named-return initialisers). -/
def DFnCertAE.slice (c : DFnCertAE) (body : List MStmt) : List MStmt :=
  ((c.rest body).drop c.preRets.length).take c.slLen

/-- The model's post-modifier body (before the final `stop` or `returnValues`). -/
def DFnCertAE.post (c : DFnCertAE) (body : List MStmt) : List MStmt :=
  (((c.rest body).drop c.preRets.length).drop c.slLen).dropLast

/-- Initial local links at the mid point: parameters plus any `preRets` named returns. -/
def preRetLinksE (c : DFnCertAE) : List LocalLink :=
  c.params ++ c.preRets.map fun r => ⟨r, r, 1, false⟩

/-- Common checks shared by void and non-void `restricted`+`StCA` entry points. -/
def chkFnAEBase (c : DFnCertAE) (cfn : FunctionDef) (cls : List SolidCore.Solidity.Source.Stmt)
    (nMS nMD nCheck : String) : Bool :=
  nMS == c.nMS && nMD == c.nMD && nCheck == c.nCheck &&
  cls.all (cleanOKB c.params) && paramsOKA c.params cfn.params && !cfn.payable &&
  guardsOKB (some c.guards) c.params && c.assume.imms.isEmpty && !c.assume.cleanBoolSlots &&
  c.params.all (fun l => l.c != "_sol_hoist_0" && l.c != "_sol_hoist_1" && !isOzModTemp l.m)

/-- **The `restricted` + external-call entry checker** (void and non-void). -/
def chkFnAE (st : DStatic) (c : DFnCertAE) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue (some c.guards) true body, ozModBody? cfn.body with
  | some rest, some (cls, (nMS, nMD, nCheck), post) =>
      chkFnAEBase c cfn cls nMS nMD nCheck &&
      if c.rets.isEmpty then
        c.preRets.isEmpty && cfn.returns.isEmpty &&
        decide ((cfn.params.map (·.name)).Nodup) &&
        decide (c.slLen < rest.length) && (rest.getLast?.map MSV.isStop == some true) &&
        ((chkStmtE { st with checked := true } c.assume c.noAlias
          { locals := c.params, smallArr := c.assume.smallArraySlots }
          yulMemoryCallRangeLimit [] (.entry []) c.body
          ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) == some false
      else
        match chkPreRets c.preRets rest with
        | none => false
        | some rest1 =>
            match rest1.getLast? >>= MSV.returnValues? with
            | none => false
            | some es =>
                let S0 := { namedScope (preRetLinksE c) cfn.returns with
                  smallArr := c.assume.smallArraySlots }
                let specs := c.rets.map retSpec
                decide (c.slLen < rest1.length) &&
                retsOKB cfn.returns c.rets &&
                decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
                cfn.returns.all (fun b => !b.isStorageRef && b.name != "_sol_hoist_0" &&
                  b.name != "_sol_hoist_1" && !isOzModTemp b.name) &&
                c.preRets.all (fun r => cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty)) &&
                c.params.all (fun l => !c.preRets.contains l.m) &&
                match chkStmtE { st with checked := true } c.assume c.noAlias S0
                    yulMemoryCallRangeLimit [] (.entry specs) c.body
                    ((rest1.drop c.slLen).dropLast) post with
                | none => false
                | some o => !o.rv && (declsOf post).isEmpty &&
                    (!o.ft || namedLinksB o.S cfn.returns es specs)
  | _, _ => false

end VeritySolidCore.Direct.Bytes
