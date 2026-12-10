import SolidCore.Solidity.Checked


open SolidCore.Solidity

namespace VeritySolidCore
namespace Examples
namespace CounterSurface

def importedSourceName : String := "Counter.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Counter"
  abstract := false
  bases := []
  items := [(ContractItem.stateVar
  { name := "total",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.errorDecl
  { name := "TooLarge",
    params := [{ name := some "v", ty := Ty.uint 256, location := none }] }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "add",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "v", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.ident "v") (Expr.literal (Literal.number "1000"))) (Stmt.revertCall (Expr.call (Expr.ident "TooLarge") [Arg.positional (Expr.ident "v")])) none, Stmt.expr (Expr.assign (Expr.ident "total") AssignOp.assign (Expr.binary BinaryOp.add (Expr.ident "total") (Expr.ident "v"))), Stmt.returnValues (some (Expr.ident "total"))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.35", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end CounterSurface
end Examples
end VeritySolidCore
