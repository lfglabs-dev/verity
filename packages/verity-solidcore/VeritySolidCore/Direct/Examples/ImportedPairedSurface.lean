import SolidCore.Solidity.Checked

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedPairedSurface

def importedSourceName : String := "Paired.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Paired"
  abstract := false
  bases := []
  items := [(ContractItem.structDecl
  { name := "Flags",
    fields := [{ name := "first", ty := Ty.bool }, { name := "second", ty := Ty.bool }] }), (ContractItem.structDecl
  { name := "PairedStorage",
    fields := [{ name := "mode", ty := Ty.uint 16 }, { name := "flags", ty := Ty.mapping (Ty.uint 256) (Ty.user ({ segments := ["Flags"] })) }, { name := "values", ty := Ty.mapping (Ty.uint 256) (Ty.uint 256) }] }), (ContractItem.errorDecl
  { name := "OutOfRange",
    params := [{ name := some "got", ty := Ty.uint 256, location := none }, { name := some "masked", ty := Ty.uint 256, location := none }] }), (ContractItem.errorDecl
  { name := "ModeLocked",
    params := [{ name := some "masked", ty := Ty.uint 256, location := none }] }), (ContractItem.stateVar
  { name := "PAIRED_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x5a6b7c8d9e0fa1b2c3d4e5f60718293a4b5c6d7e8f9a0b1c2d3e4f5a6b7c8d00")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_store",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["PairedStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 40898068642970516739887442516724989914331590891011675470357516491554312457472)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_getFlags",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "a", ty := Ty.bool, location := none }, { name := some "b", ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "f", ty := Ty.user ({ segments := ["Flags"] }), location := some DataLocation.storage }] (some (Expr.index (Expr.member (Expr.call (Expr.ident "_store") []) "flags") (Expr.ident "id"))), Stmt.returnValues (some (Expr.tuple [TupleItem.value (Expr.member (Expr.ident "f") "first"), TupleItem.value (Expr.member (Expr.ident "f") "second")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "pairFlags",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "lo", ty := Ty.bool, location := none }, { name := some "hi", ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "_getFlags") [Arg.positional (Expr.ident "id")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "checkBound",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.lt (Expr.ident "x") (Expr.literal (Literal.number "100"))), Arg.positional (Expr.call (Expr.ident "OutOfRange") [Arg.positional (Expr.ident "x"), Arg.positional (Expr.binary BinaryOp.bitAnd (Expr.ident "x") (Expr.literal (Literal.number "0xff")))])]), Stmt.returnValues (some (Expr.ident "x"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_isLocked",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.binary BinaryOp.ne (Expr.binary BinaryOp.bitAnd (Expr.member (Expr.call (Expr.ident "_store") []) "mode") (Expr.literal (Literal.number "1"))) (Expr.literal (Literal.number "0"))))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "guardActive",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.unary UnaryOp.logicalNot (Expr.call (Expr.ident "_isLocked") [])), Arg.positional (Expr.call (Expr.ident "ModeLocked") [Arg.positional (Expr.binary BinaryOp.bitAnd (Expr.ident "x") (Expr.literal (Literal.number "0xff")))])]), Stmt.ifElse (Expr.binary BinaryOp.eq (Expr.ident "x") (Expr.literal (Literal.number "0"))) (Stmt.block [Stmt.revertCall (Expr.call (Expr.ident "OutOfRange") [Arg.positional (Expr.ident "x"), Arg.positional (Expr.binary BinaryOp.bitAnd (Expr.ident "x") (Expr.literal (Literal.number "0xff")))])]) none, Stmt.returnValues (some (Expr.ident "x"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_setVal",
    visibility := some Visibility.private_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "v", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.call (Expr.ident "_store") []) "values") (Expr.ident "id")) AssignOp.assign (Expr.ident "v"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "uncheckedWrite",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "v", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.unchecked (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_setVal") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "v")])])]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedPairedSurface
end Examples
end Direct
end VeritySolidCore
