import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.NamedEntry

/-!
# Generator for entry functions with named returns

`genFnN` mirrors `genFn` for `chkFnN`: the model's last statement is the returned tuple, the
SolidCore body starts with the named returns holding `0`. Untrusted, like `genFn`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source

/-- **The generator** for `chkFnN`. -/
def genFnN (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : DFnCert :=
  let c := genFn st body cfn
  let rest := (chkPrologue c.guards c.fmp body).getD []
  let S0 := namedScope c.params cfn.returns (if c.guards.isSome && c.fmp then some 128 else none)
  let b := ((genStmt 128 st c.assume S0 (.entry (c.rets.map retSpec)) rest.dropLast
    cfn.body).map (·.1)).getD .skip
  { c with void := false, body := b }

/-- Either checker: the plain one, or the named-return one. -/
def chkFnAny (st : DStatic) (named : Bool) (c : DFnCert) (body : List MStmt)
    (cfn : FunctionDef) : Bool :=
  if named then chkFnN st c body cfn else chkFn st c body cfn

end VeritySolidCore.Direct
