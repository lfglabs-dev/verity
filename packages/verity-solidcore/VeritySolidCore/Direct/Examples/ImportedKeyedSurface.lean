import SolidCore.Solidity.Checked

/-! The imported keyed example contract (`Contracts/SolidityImportSmoke/SolAstCert/Keyed.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedKeyedSurface

def importedSourceName : String := "Keyed.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.library
  name := "AddrSet"
  abstract := false
  bases := []
  items := [(ContractItem.structDecl
  { name := "Set",
    fields := [{ name := "_values", ty := Ty.array (Ty.bytesN 32) (none) }, { name := "_positions", ty := Ty.mapping (Ty.bytesN 32) (Ty.uint 256) }] }), (ContractItem.structDecl
  { name := "AddressSet",
    fields := [{ name := "_inner", ty := Ty.user ({ segments := ["Set"] }) }] }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_contains",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [{ name := some "set", ty := Ty.user ({ segments := ["Set"] }), location := some DataLocation.storage }, { name := some "value", ty := Ty.bytesN 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.binary BinaryOp.ne (Expr.index (Expr.member (Expr.ident "set") "_positions") (Expr.ident "value")) (Expr.literal (Literal.number "0"))))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "contains",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [{ name := some "set", ty := Ty.user ({ segments := ["AddressSet"] }), location := some DataLocation.storage }, { name := some "value", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "_contains") [Arg.positional (Expr.member (Expr.ident "set") "_inner"), Arg.positional (Expr.call (Expr.typeName (Ty.bytesN 32)) [Arg.positional (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.call (Expr.typeName (Ty.uint 160)) [Arg.positional (Expr.ident "value")])])])]))]) })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Keyed"
  abstract := false
  bases := []
  items := [(ContractItem.usingDecl
  { library := { segments := ["AddrSet"] },
    functions := [],
    target := some (Ty.user ({ segments := ["AddrSet", "AddressSet"] })),
    global := false }), (ContractItem.structDecl
  { name := "SlotEntry",
    fields := [{ name := "first", ty := Ty.uint 16 }, { name := "second", ty := Ty.uint 16 }] }), (ContractItem.structDecl
  { name := "KeyedStorage",
    fields := [{ name := "enabled", ty := Ty.user ({ segments := ["AddrSet", "AddressSet"] }) }, { name := "entries", ty := Ty.mapping (Ty.uint 32) (Ty.mapping (Ty.address false) (Ty.user ({ segments := ["SlotEntry"] }))) }, { name := "notes", ty := Ty.mapping (Ty.address false) (Ty.mapping (Ty.address false) (Ty.uint 256)) }, { name := "tags", ty := Ty.mapping (Ty.bytesN 32) (Ty.bool) }] }), (ContractItem.eventDecl
  { name := "NoteSet",
    params := [{ name := some "owner", ty := Ty.address false, indexed := true }, { name := some "actor", ty := Ty.address false, indexed := true }, { name := some "value", ty := Ty.uint 256, indexed := false }],
    anonymous := false }), (ContractItem.stateVar
  { name := "KEYED_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x4a5b6c7d8e9fa0b1c2d3e4f5061728394a5b6c7d8e9fa0b1c2d3e4f506172800")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_store",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["KeyedStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 33632682651675344937336973873641194781563747010874305264290905703266251122688)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "isEnabled",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.member (Expr.call (Expr.ident "_store") []) "enabled") "contains") [Arg.positional (Expr.ident "who")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_narrow",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 32, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.ident "id") (Expr.member (Expr.typeName (Ty.uint 32)) "max")) (Stmt.expr (Expr.call (Expr.ident "revert") [])) none, Stmt.returnValues (some (Expr.call (Expr.typeName (Ty.uint 32)) [Arg.positional (Expr.ident "id")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "pairOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := some "a", ty := Ty.uint 16, location := none }, { name := some "b", ty := Ty.uint 16, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["KeyedStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_store") [])), Stmt.varDecl [{ name := some "k", ty := Ty.uint 32, location := none }] (some (Expr.call (Expr.ident "_narrow") [Arg.positional (Expr.ident "id")])), Stmt.returnValues (some (Expr.tuple [TupleItem.value (Expr.member (Expr.index (Expr.index (Expr.member (Expr.ident "$") "entries") (Expr.ident "k")) (Expr.ident "who")) "first"), TupleItem.value (Expr.member (Expr.index (Expr.index (Expr.member (Expr.ident "$") "entries") (Expr.ident "k")) (Expr.ident "who")) "second")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_setNote",
    visibility := some Visibility.private_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "owner", ty := Ty.address false, location := none }, { name := some "actor", ty := Ty.address false, location := none }, { name := some "value", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["KeyedStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_store") [])), Stmt.ifElse (Expr.binary BinaryOp.eq (Expr.ident "owner") (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.literal (Literal.number "0"))])) (Stmt.expr (Expr.call (Expr.ident "revert") [])) none, Stmt.expr (Expr.assign (Expr.index (Expr.index (Expr.member (Expr.ident "$") "notes") (Expr.ident "owner")) (Expr.ident "actor")) AssignOp.assign (Expr.ident "value")), Stmt.emitEvent (Expr.call (Expr.ident "NoteSet") [Arg.positional (Expr.ident "owner"), Arg.positional (Expr.ident "actor"), Arg.positional (Expr.ident "value")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "clearNote",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "owner", ty := Ty.address false, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_setNote") [Arg.positional (Expr.ident "owner"), Arg.positional (Expr.member (Expr.ident "msg") "sender"), Arg.positional (Expr.literal (Literal.number "0"))])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_tagKey",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.bytesN 32, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "keccak256") [Arg.positional (Expr.call (Expr.member (Expr.ident "abi") "encode") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "who")])]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "hasTag",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "k", ty := Ty.bytesN 32, location := none }] (some (Expr.call (Expr.ident "_tagKey") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "who")])), Stmt.returnValues (some (Expr.index (Expr.member (Expr.call (Expr.ident "_store") []) "tags") (Expr.ident "k")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_setTag",
    visibility := some Visibility.private_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }, { name := some "flag", ty := Ty.bool, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "k", ty := Ty.bytesN 32, location := none }] (some (Expr.call (Expr.ident "_tagKey") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "who")])), Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.call (Expr.ident "_store") []) "tags") (Expr.ident "k")) AssignOp.assign (Expr.ident "flag"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "clearTag",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }, { name := some "who", ty := Ty.address false, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_setTag") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "who"), Arg.positional (Expr.literal (Literal.bool false))])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "version",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := none, ty := Ty.string, location := some DataLocation.memory }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.literal (Literal.string "1.0.0")))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedKeyedSurface
end Examples
end Direct
end VeritySolidCore
