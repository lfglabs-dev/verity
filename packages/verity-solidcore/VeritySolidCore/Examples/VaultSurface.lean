import SolidCore.Solidity.Checked

/-! The ERC-7201 vault (`Contracts/SolidityImportSmoke/SolAstCert/Vault.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Examples
namespace VaultSurface

def importedSourceName : String := "Vault.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Vault"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "NullAmount",
    params := [] }), (ContractItem.structDecl
  { name := "Position",
    fields := [{ name := "amount", ty := Ty.uint 128 }, { name := "since", ty := Ty.uint 64 }, { name := "active", ty := Ty.bool }] }), (ContractItem.structDecl
  { name := "VaultStorage",
    fields := [{ name := "total", ty := Ty.uint 256 }, { name := "positions", ty := Ty.mapping (Ty.address false) (Ty.user ({ segments := ["Position"] })) }] }), (ContractItem.stateVar
  { name := "VAULT_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x2a1d1e8d2e8b55b7a4d6f9c38f0c7a4e3b8b4b1b3a7c4b2d1e0f9a8b7c6d5e00")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_vault",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 19048589064020329684997145409100542272842403605378091873720897932811549105664)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "total",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.call (Expr.ident "_vault") []) "total"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "amountOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "owner", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.uint 128, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.index (Expr.member (Expr.call (Expr.ident "_vault") []) "positions") (Expr.ident "owner")) "amount"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "open",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "owner", ty := Ty.address false, location := none }, { name := some "amount", ty := Ty.uint 256, location := none }, { name := some "since", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.ne (Expr.ident "amount") (Expr.literal (Literal.number "0"))), Arg.positional (Expr.call (Expr.ident "NullAmount") [])]), Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_vault") [])), Stmt.expr (Expr.assign (Expr.member (Expr.index (Expr.member (Expr.ident "$") "positions") (Expr.ident "owner")) "amount") AssignOp.assign (Expr.call (Expr.typeName (Ty.uint 128)) [Arg.positional (Expr.ident "amount")])), Stmt.expr (Expr.assign (Expr.member (Expr.index (Expr.member (Expr.ident "$") "positions") (Expr.ident "owner")) "since") AssignOp.assign (Expr.call (Expr.typeName (Ty.uint 64)) [Arg.positional (Expr.ident "since")])), Stmt.expr (Expr.assign (Expr.member (Expr.index (Expr.member (Expr.ident "$") "positions") (Expr.ident "owner")) "active") AssignOp.assign (Expr.literal (Literal.bool true))), Stmt.expr (Expr.assign (Expr.member (Expr.ident "$") "total") AssignOp.assign (Expr.binary BinaryOp.add (Expr.member (Expr.ident "$") "total") (Expr.ident "amount")))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end VaultSurface
end Examples
end VeritySolidCore
