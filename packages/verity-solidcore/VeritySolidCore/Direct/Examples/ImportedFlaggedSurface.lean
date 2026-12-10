import SolidCore.Solidity.Checked

/-! The imported enum-and-keys contract (`Contracts/SolidityImportSmoke/SolAstCert/Flagged.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedFlaggedSurface

def importedSourceName : String := "Flagged.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.library
  name := "Bits"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "has",
    visibility := some Visibility.internal_,
    mutability := StateMutability.pure,
    params := [{ name := some "word", ty := Ty.uint 256, location := none }, { name := some "k", ty := Ty.user ({ segments := ["Kind"] }), location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.binary BinaryOp.ne (Expr.binary BinaryOp.bitAnd (Expr.ident "word") (Expr.binary BinaryOp.shl (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.literal (Literal.number "1"))]) (Expr.call (Expr.typeName (Ty.uint 8)) [Arg.positional (Expr.ident "k")]))) (Expr.literal (Literal.number "0"))))]) })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Flagged"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "Missing",
    params := [{ name := some "id", ty := Ty.uint 256, location := none }] }), (ContractItem.structDecl
  { name := "Header",
    fields := [{ name := "owner", ty := Ty.address false }, { name := "on", ty := Ty.bool }, { name := "extra", ty := Ty.array (Ty.uint 256) (some 4) }] }), (ContractItem.structDecl
  { name := "Entry",
    fields := [{ name := "head", ty := Ty.user ({ segments := ["Header"] }) }, { name := "bits", ty := Ty.mapping (Ty.uint 32) (Ty.uint 256) }] }), (ContractItem.structDecl
  { name := "FlaggedStorage",
    fields := [{ name := "entries", ty := Ty.mapping (Ty.uint 32) (Ty.user ({ segments := ["Entry"] })) }, { name := "owners", ty := Ty.mapping (Ty.uint 256) (Ty.address false) }] }), (ContractItem.stateVar
  { name := "FLAGGED_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x5b2e1d0c9f8e7d6c5b4a3f2e1d0c9b8a7f6e5d4c3b2a1f0e9d8c7b6a5f4e3d00")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_flagged",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["FlaggedStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 41241944677023735287797283639147387116222407745022088903441837821904146021632)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_has",
    visibility := some Visibility.private_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 32, location := none }, { name := some "id", ty := Ty.uint 32, location := none }, { name := some "k", ty := Ty.user ({ segments := ["Kind"] }), location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.typeName (Ty.user ({ segments := ["Bits"] }))) "has") [Arg.positional (Expr.index (Expr.member (Expr.index (Expr.member (Expr.call (Expr.ident "_flagged") []) "entries") (Expr.ident "group")) "bits") (Expr.ident "id")), Arg.positional (Expr.ident "k")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "hasFirst",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 32, location := none }, { name := some "id", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "_has") [Arg.positional (Expr.ident "group"), Arg.positional (Expr.ident "id"), Arg.positional (Expr.member (Expr.typeName (Ty.user ({ segments := ["Kind"] }))) "First")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "hasFourth",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "group", ty := Ty.uint 32, location := none }, { name := some "id", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "_has") [Arg.positional (Expr.ident "group"), Arg.positional (Expr.ident "id"), Arg.positional (Expr.member (Expr.typeName (Ty.user ({ segments := ["Kind"] }))) "Fourth")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "ownerOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "owner", ty := Ty.address false, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "owner") AssignOp.assign (Expr.index (Expr.member (Expr.call (Expr.ident "_flagged") []) "owners") (Expr.ident "id"))), Stmt.ifElse (Expr.binary BinaryOp.eq (Expr.ident "owner") (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.literal (Literal.number "0"))])) (Stmt.revertCall (Expr.call (Expr.ident "Missing") [Arg.positional (Expr.ident "id")])) none]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.freeEnum
  { name := "Kind",
    cases := ["First", "Second", "Third", "Fourth"] }, SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedFlaggedSurface
end Examples
end Direct
end VeritySolidCore
