import SolidCore.Solidity.Checked

/-! The imported notices contract (`Contracts/SolidityImportSmoke/SolAstCert/Notices.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedNoticesSurface

def importedSourceName : String := "Notices.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Notices"
  abstract := false
  bases := []
  items := [(ContractItem.eventDecl
  { name := "Moved",
    params := [{ name := some "from", ty := Ty.address false, indexed := true }, { name := some "to", ty := Ty.address false, indexed := true }, { name := some "amount", ty := Ty.uint 256, indexed := false }],
    anonymous := false }), (ContractItem.eventDecl
  { name := "Flagged",
    params := [{ name := some "on", ty := Ty.bool, indexed := false }, { name := some "epoch", ty := Ty.uint 64, indexed := false }],
    anonymous := false }), (ContractItem.eventDecl
  { name := "Tagged",
    params := [{ name := some "tag", ty := Ty.uint 8, indexed := true }, { name := some "value", ty := Ty.uint 256, indexed := false }],
    anonymous := false }), (ContractItem.errorDecl
  { name := "InvalidOwner",
    params := [{ name := some "owner", ty := Ty.address false, location := none }] }), (ContractItem.eventDecl
  { name := "Approval",
    params := [{ name := some "owner", ty := Ty.address false, indexed := true }, { name := some "spender", ty := Ty.address false, indexed := true }, { name := some "value", ty := Ty.uint 256, indexed := false }],
    anonymous := false }), (ContractItem.stateVar
  { name := "total",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.structDecl
  { name := "SpenderLimits",
    fields := [{ name := "allowance", ty := Ty.mapping (Ty.address false) (Ty.mapping (Ty.address false) (Ty.uint 256)) }] }), (ContractItem.stateVar
  { name := "ALLOWANCES_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x3a7b1c2d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e800")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_allowances",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["SpenderLimits"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 26451661877146096417706702137636708156694369133167191119554282355064181352448)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_approve",
    visibility := some Visibility.internal_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "owner", ty := Ty.address false, location := none }, { name := some "spender", ty := Ty.address false, location := none }, { name := some "value", ty := Ty.uint 256, location := none }, { name := some "emitEvent", ty := Ty.bool, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.eq (Expr.ident "owner") (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.literal (Literal.number "0"))])) (Stmt.revertCall (Expr.call (Expr.ident "InvalidOwner") [Arg.positional (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.literal (Literal.number "0"))])])) none, Stmt.expr (Expr.assign (Expr.index (Expr.index (Expr.member (Expr.call (Expr.ident "_allowances") []) "allowance") (Expr.ident "owner")) (Expr.ident "spender")) AssignOp.assign (Expr.ident "value")), Stmt.ifElse (Expr.ident "emitEvent") (Stmt.emitEvent (Expr.call (Expr.ident "Approval") [Arg.positional (Expr.ident "owner"), Arg.positional (Expr.ident "spender"), Arg.positional (Expr.ident "value")])) none]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "approve",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "spender", ty := Ty.address false, location := none }, { name := some "value", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_approve") [Arg.positional (Expr.member (Expr.ident "msg") "sender"), Arg.positional (Expr.ident "spender"), Arg.positional (Expr.ident "value"), Arg.positional (Expr.literal (Literal.bool true))])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "move",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "to", ty := Ty.address false, location := none }, { name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.emitEvent (Expr.call (Expr.ident "Moved") [Arg.positional (Expr.member (Expr.ident "msg") "sender"), Arg.positional (Expr.ident "to"), Arg.positional (Expr.ident "amount")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "flag",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "epoch", ty := Ty.uint 64, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.emitEvent (Expr.call (Expr.ident "Flagged") [Arg.positional (Expr.binary BinaryOp.gt (Expr.ident "epoch") (Expr.literal (Literal.number "5"))), Arg.positional (Expr.ident "epoch")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "tag",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "t", ty := Ty.uint 8, location := none }, { name := some "value", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.emitEvent (Expr.call (Expr.ident "Tagged") [Arg.positional (Expr.ident "t"), Arg.positional (Expr.ident "value")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "add",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "total") AssignOp.assign (Expr.binary BinaryOp.add (Expr.ident "total") (Expr.ident "amount"))), Stmt.emitEvent (Expr.call (Expr.ident "Moved") [Arg.positional (Expr.member (Expr.ident "msg") "sender"), Arg.positional (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.ident "this")]), Arg.positional (Expr.ident "amount")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "nothing",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "revert") [])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "needs",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "a", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.gt (Expr.ident "a") (Expr.literal (Literal.number "1"))), Arg.positional (Expr.literal (Literal.string "too small"))])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "never",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "revert") [Arg.positional (Expr.literal (Literal.string "nope"))])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "sure",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "a", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "assert") [Arg.positional (Expr.binary BinaryOp.ne (Expr.ident "a") (Expr.literal (Literal.number "3")))])]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedNoticesSurface
end Examples
end Direct
end VeritySolidCore
