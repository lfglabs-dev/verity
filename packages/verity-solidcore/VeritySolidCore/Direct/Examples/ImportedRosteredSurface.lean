import SolidCore.Solidity.Checked

/-! The imported struct-member storage-argument contract (`Contracts/SolidityImportSmoke/SolAstCert/Rostered.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedRosteredSurface

def importedSourceName : String := "Rostered.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.library
  name := "U32Set"
  abstract := false
  bases := []
  items := [(ContractItem.structDecl
  { name := "Set",
    fields := [{ name := "_values", ty := Ty.array (Ty.uint 256) (some 4) }, { name := "_positions", ty := Ty.mapping (Ty.uint 32) (Ty.uint 256) }] }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "contains",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [{ name := some "set", ty := Ty.user ({ segments := ["Set"] }), location := some DataLocation.storage }, { name := some "item", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.binary BinaryOp.ne (Expr.index (Expr.member (Expr.ident "set") "_positions") (Expr.ident "item")) (Expr.literal (Literal.number "0"))))]) })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Rostered"
  abstract := false
  bases := []
  items := [(ContractItem.usingDecl
  { library := { segments := ["U32Set"] },
    functions := [],
    target := some (Ty.user ({ segments := ["U32Set", "Set"] })),
    global := false }), (ContractItem.structDecl
  { name := "Group",
    fields := [{ name := "owner", ty := Ty.address false }, { name := "created", ty := Ty.uint 64 }, { name := "members", ty := Ty.user ({ segments := ["U32Set", "Set"] }) }, { name := "banned", ty := Ty.user ({ segments := ["U32Set", "Set"] }) }] }), (ContractItem.structDecl
  { name := "RosterStorage",
    fields := [{ name := "global", ty := Ty.user ({ segments := ["U32Set", "Set"] }) }, { name := "groups", ty := Ty.mapping (Ty.uint 32) (Ty.user ({ segments := ["Group"] })) }] }), (ContractItem.stateVar
  { name := "ROSTER_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x5e6f7a8b9cadbecfd0e1f2031425364758697a8b9cadbecfd0e1f20314253600")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_roster",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["RosterStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 42714373568004528545506533724778091025674805154809918734819494880671424656896)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_group",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.user ({ segments := ["Group"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.index (Expr.member (Expr.call (Expr.ident "_roster") []) "groups") (Expr.ident "id")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isGlobal",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "value", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.member (Expr.call (Expr.ident "_roster") []) "global") "contains") [Arg.positional (Expr.ident "value")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isMember",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }, { name := some "value", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.member (Expr.call (Expr.ident "_group") [Arg.positional (Expr.ident "id")]) "members") "contains") [Arg.positional (Expr.ident "value")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isBanned",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }, { name := some "value", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.member (Expr.call (Expr.ident "_group") [Arg.positional (Expr.ident "id")]) "banned") "contains") [Arg.positional (Expr.ident "value")]))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedRosteredSurface
end Examples
end Direct
end VeritySolidCore
