import SolidCore.Solidity.Checked

/-! The imported OpenZeppelin 5 AccessManaged reproducer (`Contracts/SolidityImportSmoke/SolAstCert/Managed.sol`), as
`solidity-lean`'s importer (`scripts/solc_ast_to_lean_source.py`, solc 0.8.35) reads it. -/

open SolidCore.Solidity

namespace VeritySolidCore
namespace Direct
namespace Examples
namespace ImportedManagedSurface

def importedSourceName : String := "Managed.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.interface
  name := "IAuthority"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "canCall",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "caller", ty := Ty.address false, location := none }, { name := some "target", ty := Ty.address false, location := none }, { name := some "selector", ty := Ty.bytesN 4, location := none }],
    returns := [{ name := some "allowed", ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := none })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.interface
  name := "IAccessManager"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "consumeScheduledOp",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "caller", ty := Ty.address false, location := none }, { name := some "data", ty := Ty.bytes, location := some DataLocation.calldata }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := none })] }

def importedContractDecl2 : ContractDecl :=
{ kind := ContractKind.interface
  name := "IBalanceOf"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "balanceOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "account", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := none })] }

def importedContractDecl3 : ContractDecl :=
{ kind := ContractKind.library
  name := "AuthorityUtils"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "canCallWithDelay",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [{ name := some "authority", ty := Ty.address false, location := none }, { name := some "caller", ty := Ty.address false, location := none }, { name := some "target", ty := Ty.address false, location := none }, { name := some "selector", ty := Ty.bytesN 4, location := none }],
    returns := [{ name := some "immediate", ty := Ty.bool, location := none }, { name := some "delay", ty := Ty.uint 32, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "data", ty := Ty.bytes, location := some DataLocation.memory }] (some (Expr.call (Expr.member (Expr.ident "abi") "encodeCall") [Arg.positional (Expr.member (Expr.typeName (Ty.user ({ segments := ["IAuthority"] }))) "canCall"), Arg.positional (Expr.tuple [TupleItem.value (Expr.ident "caller"), TupleItem.value (Expr.ident "target"), TupleItem.value (Expr.ident "selector")])])), Stmt.asmIdiom (AsmIdiom.staticcallBoolUint32 "authority" "data" "immediate" "delay")]) })] }

def importedContractDecl4 : ContractDecl :=
{ kind := ContractKind.library
  name := "FlagLib"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "setBit",
    visibility := some Visibility.internal_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "self", ty := Ty.mapping (Ty.uint 32) (Ty.uint 256), location := some DataLocation.storage }, { name := some "id", ty := Ty.uint 32, location := none }, { name := some "bitIdx", ty := Ty.uint 8, location := none }, { name := some "allowed", ty := Ty.bool, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "data", ty := Ty.uint 256, location := none }] (some (Expr.index (Expr.ident "self") (Expr.ident "id"))), Stmt.varDecl [{ name := some "bit", ty := Ty.uint 256, location := none }] (some (Expr.binary BinaryOp.shl (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.literal (Literal.number "1"))]) (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.ident "bitIdx")]))), Stmt.expr (Expr.assign (Expr.index (Expr.ident "self") (Expr.ident "id")) AssignOp.assign (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.ternary (Expr.ident "allowed") (Expr.binary BinaryOp.bitOr (Expr.ident "data") (Expr.ident "bit")) (Expr.binary BinaryOp.bitAnd (Expr.ident "data") (Expr.unary UnaryOp.bitNot (Expr.ident "bit"))))]))]) })] }

def importedContractDecl5 : ContractDecl :=
{ kind := ContractKind.library
  name := "BucketLib"
  abstract := false
  bases := []
  items := [(ContractItem.structDecl
  { name := "Bucket",
    fields := [{ name := "available", ty := Ty.uint 104 }, { name := "updatedAt", ty := Ty.uint 32 }] }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setAvailable",
    visibility := some Visibility.internal_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "self", ty := Ty.user ({ segments := ["Bucket"] }), location := some DataLocation.storage }, { name := some "available", ty := Ty.uint 104, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.member (Expr.ident "self") "available") AssignOp.assign (Expr.ident "available")), Stmt.expr (Expr.assign (Expr.member (Expr.ident "self") "updatedAt") AssignOp.assign (Expr.call (Expr.typeName (Ty.uint 32)) [Arg.positional (Expr.member (Expr.ident "block") "timestamp")]))]) })] }

def importedContractDecl6 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Managed"
  abstract := false
  bases := []
  items := [(ContractItem.errorDecl
  { name := "AccessManagedUnauthorized",
    params := [{ name := some "caller", ty := Ty.address false, location := none }] }), (ContractItem.structDecl
  { name := "AccessManagedStorage",
    fields := [{ name := "_authority", ty := Ty.address false }, { name := "_consumingSchedule", ty := Ty.bool }] }), (ContractItem.stateVar
  { name := "AccessManagedStorageLocation",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0xf3177357ab46d8af007ab3fdb9af81da189e1068fefdc0073dca88a2cab40a00")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_getAccessManagedStorage",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["AccessManagedStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 109953455752606422573437920188507504950042604195039080537717645949022044948992)]) }), ContractItem.modifierDecl
  { name := "restricted"
    params := []
    virtual := false
    override? := none
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "_checkCanCall") [Arg.positional (Expr.call (Expr.ident "_msgSender") []), Arg.positional (Expr.call (Expr.ident "_msgData") [])]), Stmt.modifierPlaceholder]) }, (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_msgSender",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.address false, location := none }],
    virtual := true,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.ident "msg") "sender"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_msgData",
    visibility := some Visibility.internal_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.bytes, location := some DataLocation.calldata }],
    virtual := true,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.ident "msg") "data"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "authority",
    visibility := some Visibility.public_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.address false, location := none }],
    virtual := true,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["AccessManagedStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_getAccessManagedStorage") [])), Stmt.returnValues (some (Expr.member (Expr.ident "$") "_authority"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_checkCanCall",
    visibility := some Visibility.internal_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "caller", ty := Ty.address false, location := none }, { name := some "data", ty := Ty.bytes, location := some DataLocation.calldata }],
    returns := [],
    virtual := true,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "$", ty := Ty.user ({ segments := ["AccessManagedStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_getAccessManagedStorage") [])), Stmt.varDecl [{ name := some "immediate", ty := Ty.bool, location := none }, { name := some "delay", ty := Ty.uint 32, location := none }] (some (Expr.call (Expr.member (Expr.typeName (Ty.user ({ segments := ["AuthorityUtils"] }))) "canCallWithDelay") [Arg.positional (Expr.call (Expr.ident "authority") []), Arg.positional (Expr.ident "caller"), Arg.positional (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.ident "this")]), Arg.positional (Expr.call (Expr.typeName (Ty.bytesN 4)) [Arg.positional (Expr.slice (Expr.ident "data") (some (Expr.literal (Literal.number "0"))) (some (Expr.literal (Literal.number "4"))))])])), Stmt.ifElse (Expr.unary UnaryOp.logicalNot (Expr.ident "immediate")) (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.ident "delay") (Expr.literal (Literal.number "0"))) (Stmt.block [Stmt.expr (Expr.assign (Expr.member (Expr.ident "$") "_consumingSchedule") AssignOp.assign (Expr.literal (Literal.bool true))), Stmt.expr (Expr.call (Expr.member (Expr.call (Expr.typeName (Ty.user ({ segments := ["IAccessManager"] }))) [Arg.positional (Expr.call (Expr.ident "authority") [])]) "consumeScheduledOp") [Arg.positional (Expr.ident "caller"), Arg.positional (Expr.ident "data")]), Stmt.expr (Expr.assign (Expr.member (Expr.ident "$") "_consumingSchedule") AssignOp.assign (Expr.literal (Literal.bool false)))]) (some (Stmt.block [Stmt.revertCall (Expr.call (Expr.ident "AccessManagedUnauthorized") [Arg.positional (Expr.ident "caller")])]))]) none]) }), (ContractItem.structDecl
  { name := "BucketWrap",
    fields := [{ name := "tag", ty := Ty.uint 256 }, { name := "bucket", ty := Ty.user ({ segments := ["BucketLib", "Bucket"] }) }] }), (ContractItem.structDecl
  { name := "VaultStorage",
    fields := [{ name := "quota", ty := Ty.uint 256 }, { name := "cap", ty := Ty.uint 64 }, { name := "paused", ty := Ty.bool }, { name := "flags", ty := Ty.mapping (Ty.uint 32) (Ty.uint 256) }, { name := "buckets", ty := Ty.mapping (Ty.uint 32) (Ty.user ({ segments := ["BucketWrap"] })) }, { name := "ledger", ty := Ty.mapping (Ty.uint 32) (Ty.uint 256) }] }), (ContractItem.stateVar
  { name := "VAULT_LOCATION",
    ty := Ty.bytesN 32,
    visibility := some Visibility.private_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.literal (Literal.number "0x7334964e6b4990a783007346b80b19a75c66964c277a075ee87bef496eb6d400")) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "_vault",
    visibility := some Visibility.private_,
    mutability := StateMutability.pure,
    params := [],
    returns := [{ name := some "$", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.asmIdiom (AsmIdiom.storageSlotBind "$" 52108891010570647387661876964057516489835861081681197240275282102220634903552)]) }), (ContractItem.eventDecl
  { name := "FreezeUpdated",
    params := [{ name := some "paused", ty := Ty.bool, indexed := false }],
    anonymous := false }), (ContractItem.eventDecl
  { name := "QuotaUpdated",
    params := [{ name := some "quota", ty := Ty.uint 256, indexed := false }],
    anonymous := false }), (ContractItem.eventDecl
  { name := "FlagUpdated",
    params := [{ name := some "id", ty := Ty.uint 32, indexed := false }, { name := some "flag", ty := Ty.uint 8, indexed := false }, { name := some "allowed", ty := Ty.bool, indexed := false }],
    anonymous := false }), (ContractItem.eventDecl
  { name := "BucketStamped",
    params := [{ name := some "id", ty := Ty.uint 32, indexed := false }, { name := some "available", ty := Ty.uint 104, indexed := false }],
    anonymous := false }), (ContractItem.errorDecl
  { name := "InvalidBounds",
    params := [{ name := some "lo", ty := Ty.uint 16, location := none }, { name := some "hi", ty := Ty.uint 16, location := none }] }), (ContractItem.eventDecl
  { name := "BoundsUpdated",
    params := [{ name := some "lo", ty := Ty.uint 16, indexed := false }, { name := some "hi", ty := Ty.uint 16, indexed := false }],
    anonymous := false }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setFrozen",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "frozen_", ty := Ty.bool, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.member (Expr.call (Expr.ident "_vault") []) "paused") AssignOp.assign (Expr.ident "frozen_")), Stmt.emitEvent (Expr.call (Expr.ident "FreezeUpdated") [Arg.positional (Expr.ident "frozen_")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setQuota",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "newQuota", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.member (Expr.call (Expr.ident "_vault") []) "quota") AssignOp.assign (Expr.ident "newQuota")), Stmt.emitEvent (Expr.call (Expr.ident "QuotaUpdated") [Arg.positional (Expr.ident "newQuota")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setCap",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "newCap", ty := Ty.uint 64, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.member (Expr.call (Expr.ident "_vault") []) "cap") AssignOp.assign (Expr.ident "newCap"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setFlag",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }, { name := some "flag", ty := Ty.uint 8, location := none }, { name := some "allowed", ty := Ty.bool, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.member (Expr.typeName (Ty.user ({ segments := ["FlagLib"] }))) "setBit") [Arg.positional (Expr.member (Expr.call (Expr.ident "_vault") []) "flags"), Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "flag"), Arg.positional (Expr.ident "allowed")]), Stmt.emitEvent (Expr.call (Expr.ident "FlagUpdated") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "flag"), Arg.positional (Expr.ident "allowed")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "bumpQuota",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "delta", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "s", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_vault") [])), Stmt.varDecl [{ name := some "next", ty := Ty.uint 256, location := none }] (some (Expr.binary BinaryOp.add (Expr.member (Expr.ident "s") "quota") (Expr.ident "delta"))), Stmt.expr (Expr.assign (Expr.member (Expr.ident "s") "quota") AssignOp.assign (Expr.ident "next")), Stmt.emitEvent (Expr.call (Expr.ident "QuotaUpdated") [Arg.positional (Expr.ident "next")]), Stmt.returnValues (some (Expr.ident "next"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "swapQuota",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "newQuota", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "prev", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "s", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_vault") [])), Stmt.expr (Expr.assign (Expr.ident "prev") AssignOp.assign (Expr.member (Expr.ident "s") "quota")), Stmt.expr (Expr.assign (Expr.member (Expr.ident "s") "quota") AssignOp.assign (Expr.ident "newQuota")), Stmt.emitEvent (Expr.call (Expr.ident "QuotaUpdated") [Arg.positional (Expr.ident "newQuota")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "stampBucket",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }, { name := some "available", ty := Ty.uint 104, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.member (Expr.typeName (Ty.user ({ segments := ["BucketLib"] }))) "setAvailable") [Arg.positional (Expr.member (Expr.index (Expr.member (Expr.call (Expr.ident "_vault") []) "buckets") (Expr.ident "id")) "bucket"), Arg.positional (Expr.ident "available")]), Stmt.emitEvent (Expr.call (Expr.ident "BucketStamped") [Arg.positional (Expr.ident "id"), Arg.positional (Expr.ident "available")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setBounds",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "lo", ty := Ty.uint 16, location := none }, { name := some "hi", ty := Ty.uint 16, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.boolAnd (Expr.binary BinaryOp.ne (Expr.ident "lo") (Expr.literal (Literal.number "0"))) (Expr.binary BinaryOp.le (Expr.ident "lo") (Expr.ident "hi"))), Arg.positional (Expr.call (Expr.ident "InvalidBounds") [Arg.positional (Expr.ident "lo"), Arg.positional (Expr.ident "hi")])]), Stmt.expr (Expr.call (Expr.ident "require") [Arg.positional (Expr.binary BinaryOp.le (Expr.binary BinaryOp.mul (Expr.binary BinaryOp.add (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.literal (Literal.number "10000"))]) (Expr.ident "hi")) (Expr.ident "lo")) (Expr.binary BinaryOp.mul (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.ident "hi")]) (Expr.call (Expr.typeName (Ty.uint 256)) [Arg.positional (Expr.ident "hi")]))), Arg.positional (Expr.call (Expr.ident "InvalidBounds") [Arg.positional (Expr.ident "lo"), Arg.positional (Expr.ident "hi")])]), Stmt.expr (Expr.assign (Expr.member (Expr.call (Expr.ident "_vault") []) "quota") AssignOp.assign (Expr.ident "hi")), Stmt.emitEvent (Expr.call (Expr.ident "BoundsUpdated") [Arg.positional (Expr.ident "lo"), Arg.positional (Expr.ident "hi")])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "adjustLedger",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }, { name := some "addAmt", ty := Ty.uint 256, location := none }, { name := some "subAmt", ty := Ty.uint 256, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "s", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_vault") [])), Stmt.unchecked (Stmt.block [Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.ident "s") "ledger") (Expr.ident "id")) AssignOp.addAssign (Expr.ident "addAmt")), Stmt.expr (Expr.assign (Expr.index (Expr.member (Expr.ident "s") "ledger") (Expr.ident "id")) AssignOp.subAssign (Expr.ident "subAmt"))])]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "quota",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.call (Expr.ident "_vault") []) "quota"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "paused",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.member (Expr.call (Expr.ident "_vault") []) "paused"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "flagBits",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.index (Expr.member (Expr.call (Expr.ident "_vault") []) "flags") (Expr.ident "id")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "bucketInfo",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.uint 104, location := none }, { name := none, ty := Ty.uint 32, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "b", ty := Ty.user ({ segments := ["BucketLib", "Bucket"] }), location := some DataLocation.storage }] (some (Expr.member (Expr.index (Expr.member (Expr.call (Expr.ident "_vault") []) "buckets") (Expr.ident "id")) "bucket")), Stmt.returnValues (some (Expr.tuple [TupleItem.value (Expr.member (Expr.ident "b") "available"), TupleItem.value (Expr.member (Expr.ident "b") "updatedAt")]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "ledgerOf",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "id", ty := Ty.uint 32, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.index (Expr.member (Expr.call (Expr.ident "_vault") []) "ledger") (Expr.ident "id")))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "balanceVia",
    visibility := some Visibility.external_,
    mutability := StateMutability.view,
    params := [{ name := some "token", ty := Ty.address false, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.call (Expr.member (Expr.call (Expr.typeName (Ty.user ({ segments := ["IBalanceOf"] }))) [Arg.positional (Expr.ident "token")]) "balanceOf") [Arg.positional (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.ident "this")])]))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "syncQuotaFrom",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "token", ty := Ty.address false, location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [{ target := { segments := ["restricted"] }, args := [], hasArgList := false }],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "bal", ty := Ty.uint 256, location := none }] (some (Expr.call (Expr.member (Expr.call (Expr.typeName (Ty.user ({ segments := ["IBalanceOf"] }))) [Arg.positional (Expr.ident "token")]) "balanceOf") [Arg.positional (Expr.call (Expr.typeName (Ty.address false)) [Arg.positional (Expr.ident "this")])])), Stmt.varDecl [{ name := some "s", ty := Ty.user ({ segments := ["VaultStorage"] }), location := some DataLocation.storage }] (some (Expr.call (Expr.ident "_vault") [])), Stmt.expr (Expr.assign (Expr.member (Expr.ident "s") "quota") AssignOp.assign (Expr.ident "bal")), Stmt.emitEvent (Expr.call (Expr.ident "QuotaUpdated") [Arg.positional (Expr.ident "bal")])]) })] }

def importedContract : ContractDecl :=
  importedContractDecl6

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1, importedContractDecl2, importedContractDecl3, importedContractDecl4, importedContractDecl5, importedContractDecl6]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.34", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1, SourceItem.contract importedContractDecl2, SourceItem.contract importedContractDecl3, SourceItem.contract importedContractDecl4, SourceItem.contract importedContractDecl5, SourceItem.contract importedContractDecl6] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end ImportedManagedSurface
end Examples
end Direct
end VeritySolidCore
