import SolidCore.Solidity.Checked

/-! The imported ledger (`Contracts/SolidityImportSmoke/SolAstCert/Ledger.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedLedgerSurface

def importedSourceName : String := "Ledger.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Ledger"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "Insufficient",
    params := [{ name := some "have", ty := Ty.uint 256, location := none }, { name := some "want", ty := Ty.uint 256, location := none }] }), (ContractItem.errorDecl
  { name := "NullAmount",
    params := [] }), (ContractItem.eventDecl
  { name := "Moved",
    params := [{ name := some "from", ty := Ty.address false, indexed := true }, { name := some "to", ty := Ty.address false, indexed := true }, { name := some "amount", ty := Ty.uint 256, indexed := false }],
    anonymous := false }), (ContractItem.structDecl
  { name := "LedgerStorage",
    fields := [{ name := "supply", ty := Ty.uint 256 }, { name := "balances", ty := Ty.mapping (Ty.address false) (Ty.uint 256) }, { name := "epoch", ty := Ty.uint 64 }, { name := "frozen", ty := Ty.bool }] }), (ContractItem.stateVar
  { name := "LEDGER_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x5d2e6bfa1c3a49e7f1d0c8b7a6e5d4c3b2a19087f6e5d4c3b2a1908f7e6d5c00")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_ledger",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["LedgerStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 42147115113042075921082973609020509350547265046052224949353699223862225230848)]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_balance",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [{ name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.index (Expr.member (Expr.call (Expr.ident "_ledger") []) "balances") (Expr.ident "who")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "balanceOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "who", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "b", ty := Ty.uint 256, location := none }] (some (Expr.call (Expr.ident "_balance") [Arg.positional (Expr.ident "who")])), Stmt.returnValues (some (Expr.ident "b"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "mine",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.ident "_balance") [Arg.positional (Expr.member (Expr.ident "msg") "sender")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "canSpend",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "who", ty := Ty.address false, location := none }, { name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.binary BinaryOp.ge (Expr.call (Expr.ident "_balance") [Arg.positional (Expr.ident "who")]) (Expr.ident "amount")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "check",
    visibility := some Visibility.external_,
    mutability := StateMutability.pure,
    params := [{ name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.eq (Expr.ident "amount") (Expr.literal (Literal.number "0"))) (Stmt.revertCall (Expr.call (Expr.ident "NullAmount") [])) none]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_move",
    visibility := some Visibility.internal_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "from", ty := Ty.address false, location := none }, { name := some "to", ty := Ty.address false, location := none }, { name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["LedgerStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_ledger") [])), Stmt.varDecl [{ name := some "have", ty := Ty.uint 256, location := none }] (some (Expr.index (Expr.member (Expr.ident "$") "balances") (Expr.ident "from"))), Stmt.ifElse (Expr.binary BinaryOp.lt (Expr.ident "have") (Expr.ident "amount")) (Stmt.revertCall (Expr.call (Expr.ident "Insufficient") [Arg.positional (Expr.ident "have"), Arg.positional (Expr.ident "amount")])) none, Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.ident "$") "balances") (Expr.ident "from")) AssignOp.assign (Expr.binary BinaryOp.sub (Expr.ident "have") (Expr.ident "amount"))), Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.ident "$") "balances") (Expr.ident "to")) AssignOp.addAssign (Expr.ident "amount")), Stmt.emitEvent (Expr.call (Expr.ident "Moved") [Arg.positional (Expr.ident "from"), Arg.positional (Expr.ident "to"), Arg.positional (Expr.ident "amount")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "send",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "to", ty := Ty.address false, location := none }, { name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_move") [Arg.positional (Expr.member (Expr.ident "msg") "sender"), Arg.positional (Expr.ident "to"), Arg.positional (Expr.ident "amount")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "mint",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["LedgerStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_ledger") [])), Stmt.expr (Expr.assign (Expr.member (Expr.ident "$") "supply") AssignOp.addAssign (Expr.ident "amount")), Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.ident "$") "balances") (Expr.member (Expr.ident "msg") "sender")) AssignOp.addAssign (Expr.ident "amount"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setEpoch",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "e", ty := Ty.uint 64, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.member (Expr.call (Expr.ident "_ledger") []) "epoch") AssignOp.assign (Expr.ident "e"))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedLedgerSurface
end Examples
end Direct
end VeritySolidCore
