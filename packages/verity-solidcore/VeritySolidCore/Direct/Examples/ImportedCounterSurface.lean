import SolidCore.Solidity.Checked

/-! The imported counter (`Contracts/SolidityImportSmoke/SolAstCert/Counter.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. The
source's exact pragma `0.8.34` is relaxed to `^0.8.34` so that SolidCore's front end (solc
0.8.35 semantics) accepts it; nothing else differs. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedCounterSurface

def importedSourceName : String := "Counter.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Counter"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "Unused",
    params := [{ name := some "who", ty := Ty.address false, location := none }] }), (ContractItem.errorDecl
  { name := "TooLarge",
    params := [{ name := some "value", ty := Ty.uint 256, location := none }] }), (ContractItem.stateVar
  { name := "count",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "get",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.ident "count"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "add",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "delta", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.lt (Expr.ident "delta") (Expr.literal (Literal.number "1000"))), Arg.positional (Expr.call (Expr.ident "TooLarge") [Arg.positional (Expr.ident "delta")])]), Stmt.expr (Expr.assign (Expr.ident "count") AssignOp.assign (Expr.binary BinaryOp.add (Expr.ident "count") (Expr.ident "delta")))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedCounterSurface
end Examples
end Direct
end VeritySolidCore
