import SolidCore.Solidity.Checked

/-! The imported fixed-bytes-returns contract (`Contracts/SolidityImportSmoke/SolAstCert/Tagged.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedTaggedSurface

def importedSourceName : String := "Tagged.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Tagged"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "NotSet",
    params := [{ name := some "id", ty := Ty.uint 256, location := none }] }), (ContractItem.errorDecl
  { name := "WrongContext",
    params := [] }), (ContractItem.structDecl
  { name := "Item",
    fields := [{ name := "token", ty := Ty.address false }, { name := "decimals", ty := Ty.uint 8 }] }), (ContractItem.structDecl
  { name := "TaggedStorage",
    fields := [{ name := "admin", ty := Ty.address false }, { name := "consuming", ty := Ty.bool }, { name := "items", ty := Ty.mapping (Ty.uint 256) (Ty.user ({ segments := ["Item"] })) }] }), (ContractItem.stateVar
  { name := "TAGGED_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x1f2e3d4c5b6a79881f2e3d4c5b6a79881f2e3d4c5b6a79881f2e3d4c5b6a7900")) }), (ContractItem.stateVar
  { name := "TAG_SLOT",
    ty := Ty.bytesN 32,
    visibility := some Visibility.internal_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x0a1b2c3d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e8f9")) }), (ContractItem.stateVar
  { name := "SELF",
    ty := Ty.address false,
    visibility := some Visibility.private_,
    mutability := VarMutability.immutable,
    override? := none,
    init := some (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.ident "this")]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_tagged",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["TaggedStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 14103396336171384353134992513125348693796393414439645642095013539192693750016)]) }), ContractItem.modifierDecl
  { name := "onlyDirect"
    params := []
    virtual := false
    override? := none
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_checkDirect") []), Stmt.modifierPlaceholder]) }, (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_checkDirect",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.ne (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.ident "this")]) (Expr.ident "SELF")) (Stmt.revertCall (Expr.call (Expr.ident "WrongContext") [])) none]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isConsuming",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.bytesN 4, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["TaggedStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_tagged") [])), Stmt.returnValues (some (Expr.ternary (Expr.member (Expr.ident "$") "consuming") (Expr.member (Expr.member (Expr.ident "this") "isConsuming") "selector") (Expr.call (Expr.typeName (Ty.bytesN 4)) [Arg.positional (Expr.literal (Literal.number "0"))])))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "tagSlot",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.bytesN 32, location := none }],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["onlyDirect"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.ident "TAG_SLOT"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_token",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "token", ty := Ty.address false, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "token") AssignOp.assign (Expr.member (Expr.index (Expr.member (Expr.call (Expr.ident "_tagged") []) "items") (Expr.ident "id")) "token"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "tokenOf",
    visibility := some Visibility.public_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "token", ty := Ty.address false, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "token") AssignOp.assign (Expr.call (Expr.ident "_token") [Arg.positional (Expr.ident "id")])), Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.ne (Expr.ident "token") (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.literal (Literal.number "0"))])), Arg.positional (Expr.call (Expr.ident "NotSet") [Arg.positional (Expr.ident "id")])])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "decimalsOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 8, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "tokenOf") [Arg.positional (Expr.ident "id")]), Stmt.returnValues (some (Expr.member (Expr.index (Expr.member (Expr.call (Expr.ident "_tagged") []) "items") (Expr.ident "id")) "decimals"))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedTaggedSurface
end Examples
end Direct
end VeritySolidCore
