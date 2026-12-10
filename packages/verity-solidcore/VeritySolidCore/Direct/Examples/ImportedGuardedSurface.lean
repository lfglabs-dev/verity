import SolidCore.Solidity.Checked

/-! The imported guard-and-returns contract (`Contracts/SolidityImportSmoke/SolAstCert/Guarded.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedGuardedSurface

def importedSourceName : String := "Guarded.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.library
  name := "NarrowCast"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "Overflowed",
    params := [{ name := some "bits", ty := Ty.uint 8, location := none }, { name := some "value", ty := Ty.uint 256, location := none }] }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "toU32",
    visibility := some Visibility.internal_,
    mutability := StateMutability.pure,
    params := [{ name := some "value", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 32, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.ident "value") (Expr.member (Expr.typeName (Ty.uint 32)) "max")) (Stmt.revertCall (Expr.call (Expr.ident "Overflowed") [Arg.positional (Expr.literal (Literal.number "32")), Arg.positional (Expr.ident "value")])) none, Stmt.returnValues (some (Expr.call (Expr.typeName (Ty.uint 32)) [Arg.positional (Expr.ident "value")]))]) })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Guarded"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "TooLarge",
    params := [{ name := some "value", ty := Ty.uint 256, location := none }] }), ContractItem.modifierDecl
  { name := "atMost"
    params := [{ name := some "x", ty := Ty.uint 256, location := none }, { name := some "limit", ty := Ty.uint 256, location := none }]
    virtual := false
    override? := none
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.ident "x") (Expr.ident "limit")) (Stmt.revertCall (Expr.call (Expr.ident "TooLarge") [Arg.positional (Expr.ident "x")])) none, Stmt.modifierPlaceholder]) }, (ContractItem.function
  { kind := FunctionKind.function,
    name := some "narrow",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.typeName (Ty.user ({ segments := ["NarrowCast"] }))) "toU32") [Arg.positional (Expr.ident "x")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "narrowPlus",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "y", ty := Ty.uint 256, location := none }] (some (Expr.call (Expr.member (Expr.typeName (Ty.user ({ segments := ["NarrowCast"] }))) "toU32") [Arg.positional (Expr.ident "x")])), Stmt.returnValues (some (Expr.binary BinaryOp.add (Expr.ident "y") (Expr.literal (Literal.number "1"))))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "named",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "r", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "r") AssignOp.assign (Expr.ident "x"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "captured",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["atMost"] }, args := [Arg.positional (Expr.ident "x"), Arg.positional (Expr.literal (Literal.number "10"))], hasArgList := true }],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.literal (Literal.number "7")))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedGuardedSurface
end Examples
end Direct
end VeritySolidCore
