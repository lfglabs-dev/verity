import SolidCore.Solidity.Checked

/-! The imported registry (`Contracts/SolidityImportSmoke/SolAstCert/Registry.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedRegistrySurface

def importedSourceName : String := "Registry.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Registry"
  abstract := false
  bases := []
  items := [(ContractItem.structDecl
  { name := "Limits",
    fields := [{ name := "created", ty := Ty.uint 64 }, { name := "cap", ty := Ty.uint 64 }, { name := "active", ty := Ty.bool }] }), (ContractItem.structDecl
  { name := "Account",
    fields := [{ name := "limits", ty := Ty.user ({ segments := ["Limits"] }) }, { name := "balance", ty := Ty.uint 128 }, { name := "flags", ty := Ty.uint 16 }, { name := "frozen", ty := Ty.bool }] }), (ContractItem.structDecl
  { name := "RegistryStorage",
    fields := [{ name := "count", ty := Ty.uint 256 }, { name := "accounts", ty := Ty.mapping (Ty.uint 256) (Ty.mapping (Ty.address false) (Ty.user ({ segments := ["Account"] }))) }, { name := "config", ty := Ty.uint 16 }] }), (ContractItem.stateVar
  { name := "REGISTRY_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x3a1f0c9e8d7b6a5f4e3d2c1b0a9f8e7d6c5b4a3f2e1d0c9b8a7f6e5d4c3b2a00")) }), (ContractItem.stateVar
  { name := "HALT_MASK",
    ty := Ty.uint 16,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.binary BinaryOp.shl (Expr.literal (Literal.number "1")) (Expr.literal (Literal.number "0"))) }), (ContractItem.stateVar
  { name := "OWNER",
    ty := Ty.address false,
    visibility := some Visibility.private_,
    mutability := VarMutability.immutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.constructor,
    name := none,
    visibility := some Visibility.public_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "owner_", ty := Ty.address false, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "OWNER") AssignOp.assign (Expr.ident "owner_"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_registry",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["RegistryStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 26289004572365118660516380589045018627094452896132487653544697805620742138368)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_account",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.user ({ segments := ["Account"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.index (Expr.index (Expr.member (Expr.call (Expr.ident "_registry") []) "accounts") (Expr.ident "group")) (Expr.ident "who")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_isPaused",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [{ name := some "config", ty := Ty.uint 16, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.binary BinaryOp.ne (Expr.binary BinaryOp.bitAnd (Expr.ident "config") (Expr.ident "HALT_MASK")) (Expr.literal (Literal.number "0"))))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_sender",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.address false, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.ident "msg") "sender"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "balanceOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.uint 128, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.call (Expr.ident "_account") [Arg.positional (Expr.ident "group"), Arg.positional (Expr.ident "who")]) "balance"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isActive",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.member (Expr.call (Expr.ident "_account") [Arg.positional (Expr.ident "group"), Arg.positional (Expr.ident "who")]) "limits") "active"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "myFlags",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 16, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.call (Expr.ident "_account") [Arg.positional (Expr.ident "group"), Arg.positional (Expr.call (Expr.ident "_sender") [])]) "flags"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isPaused",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "_isPaused") [Arg.positional (Expr.member (Expr.call (Expr.ident "_registry") []) "config")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "owner",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.address false, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.ident "OWNER"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "low",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "x", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 64, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.typeName (Ty.uint 64)) [Arg.positional (Expr.ident "x")]))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedRegistrySurface
end Examples
end Direct
end VeritySolidCore
