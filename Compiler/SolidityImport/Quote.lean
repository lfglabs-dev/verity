import Lean
import Compiler.SolidityImport.Coverage
import Compiler.SolidityImport.Report

/-!
Term syntax for the `CompilationModel` values the importer builds.

The importer lowers Solidity to ordinary `CompilationModel` values and quotes
them here, so the elaborated definitions are the same terms a user would write.
Only the fragment the importer emits is quoted; anything else is an internal
error rather than a silently dropped field. Legacy `Stmt.ecm` closures cannot
be quoted. Closed byte transports are reconstructed from their data descriptor;
canonical compilation ignores their opaque closure.
-/

open Lean

namespace Compiler.CompilationModel.SolidityImport

variable {m : Type → Type} [Monad m] [MonadQuotation m] [MonadError m]

private def list (xs : List Term) : m Term := `([$(xs.toArray),*])

private def optNat : Option Nat → m Term
  | none => `(none)
  | some n => `(some $(quote n))

partial def quoteExpr : Expr → m Term
  | .calldatasize => `(Compiler.CompilationModel.Expr.calldatasize)
  | .shl shift value => do `(Compiler.CompilationModel.Expr.shl $(← quoteExpr shift) $(← quoteExpr value))
  | .shr shift value => do `(Compiler.CompilationModel.Expr.shr $(← quoteExpr shift) $(← quoteExpr value))
  | .keccak256 offset size => do
      `(Compiler.CompilationModel.Expr.keccak256 $(← quoteExpr offset) $(← quoteExpr size))
  | .mload offset => do `(Compiler.CompilationModel.Expr.mload $(← quoteExpr offset))
  | .tload offset => do `(Compiler.CompilationModel.Expr.tload $(← quoteExpr offset))
  | .slt a b => do `(Compiler.CompilationModel.Expr.slt $(← quoteExpr a) $(← quoteExpr b))
  | .sgt a b => do `(Compiler.CompilationModel.Expr.sgt $(← quoteExpr a) $(← quoteExpr b))
  | .sdiv a b => do `(Compiler.CompilationModel.Expr.sdiv $(← quoteExpr a) $(← quoteExpr b))
  | .smod a b => do `(Compiler.CompilationModel.Expr.smod $(← quoteExpr a) $(← quoteExpr b))
  | .sar a b => do `(Compiler.CompilationModel.Expr.sar $(← quoteExpr a) $(← quoteExpr b))
  | .byte a b => do `(Compiler.CompilationModel.Expr.byte $(← quoteExpr a) $(← quoteExpr b))
  | .signextend a b => do `(Compiler.CompilationModel.Expr.signextend $(← quoteExpr a) $(← quoteExpr b))
  | .calldataload offset => do `(Compiler.CompilationModel.Expr.calldataload $(← quoteExpr offset))
  | .literal n => `(Compiler.CompilationModel.Expr.literal $(quote n))
  | .localVar x => `(Compiler.CompilationModel.Expr.localVar $(quote x))
  | .storage x => `(Compiler.CompilationModel.Expr.storage $(quote x))
  | .param x => `(Compiler.CompilationModel.Expr.param $(quote x))
  | .blockTimestamp => `(Compiler.CompilationModel.Expr.blockTimestamp)
  | .blockNumber => `(Compiler.CompilationModel.Expr.blockNumber)
  | .chainid => `(Compiler.CompilationModel.Expr.chainid)
  | .caller => `(Compiler.CompilationModel.Expr.caller)
  | .contractAddress => `(Compiler.CompilationModel.Expr.contractAddress)
  | .selfBalance => `(Compiler.CompilationModel.Expr.selfBalance)
  | .txOrigin => `(Compiler.CompilationModel.Expr.txOrigin)
  | .baseFee => `(Compiler.CompilationModel.Expr.baseFee)
  | .gasPrice => `(Compiler.CompilationModel.Expr.gasPrice)
  | .msgValue => `(Compiler.CompilationModel.Expr.msgValue)
  | .structMember f k x => do
      `(Compiler.CompilationModel.Expr.structMember $(quote f) $(← quoteExpr k) $(quote x))
  | .structMember2 f k1 k2 x => do
      `(Compiler.CompilationModel.Expr.structMember2 $(quote f) $(← quoteExpr k1) $(← quoteExpr k2) $(quote x))
  | .storageArrayElement f i => do
      `(Compiler.CompilationModel.Expr.storageArrayElement $(quote f) $(← quoteExpr i))
  | .add a b => do `(Compiler.CompilationModel.Expr.add $(← quoteExpr a) $(← quoteExpr b))
  | .sub a b => do `(Compiler.CompilationModel.Expr.sub $(← quoteExpr a) $(← quoteExpr b))
  | .mul a b => do `(Compiler.CompilationModel.Expr.mul $(← quoteExpr a) $(← quoteExpr b))
  | .div a b => do `(Compiler.CompilationModel.Expr.div $(← quoteExpr a) $(← quoteExpr b))
  | .mod a b => do `(Compiler.CompilationModel.Expr.mod $(← quoteExpr a) $(← quoteExpr b))
  | .bitAnd a b => do `(Compiler.CompilationModel.Expr.bitAnd $(← quoteExpr a) $(← quoteExpr b))
  | .bitOr a b => do `(Compiler.CompilationModel.Expr.bitOr $(← quoteExpr a) $(← quoteExpr b))
  | .bitXor a b => do `(Compiler.CompilationModel.Expr.bitXor $(← quoteExpr a) $(← quoteExpr b))
  | .bitNot a => do `(Compiler.CompilationModel.Expr.bitNot $(← quoteExpr a))
  | .externalCall name [base, exponent] => do
      `(Compiler.CompilationModel.Expr.externalCall $(quote name) [$(← quoteExpr base), $(← quoteExpr exponent)])
  | .eq a b => do `(Compiler.CompilationModel.Expr.eq $(← quoteExpr a) $(← quoteExpr b))
  | .lt a b => do `(Compiler.CompilationModel.Expr.lt $(← quoteExpr a) $(← quoteExpr b))
  | .gt a b => do `(Compiler.CompilationModel.Expr.gt $(← quoteExpr a) $(← quoteExpr b))
  | .le a b => do `(Compiler.CompilationModel.Expr.le $(← quoteExpr a) $(← quoteExpr b))
  | .ge a b => do `(Compiler.CompilationModel.Expr.ge $(← quoteExpr a) $(← quoteExpr b))
  | .logicalNot a => do `(Compiler.CompilationModel.Expr.logicalNot $(← quoteExpr a))
  | .immutable name => `(Compiler.CompilationModel.Expr.immutable $(quote name))
  | .returndataSize => `(Compiler.CompilationModel.Expr.returndataSize)
  | .constructorArg index => `(Compiler.CompilationModel.Expr.constructorArg $(quote index))
  | e => throwError "internal: the importer cannot quote {repr e}"

private def quotePanic : Verity.Core.PanicCode → m Term
  | .arithmeticOverflow => `(Verity.Core.PanicCode.arithmeticOverflow)
  | .divisionByZero => `(Verity.Core.PanicCode.divisionByZero)

partial def quoteStmt : Stmt → m Term
  | .revertEmpty => `(Compiler.CompilationModel.Stmt.revertEmpty)
  | .ecm module args => do
      let quotedArgs ← list (← args.mapM quoteExpr)
      match module.byteTransport with
      | some (.staticUint256 resultVar selector numStaticArgs) =>
          let expected :=
            Compiler.ECM.SolidityStaticCall.uint256Module resultVar selector numStaticArgs
          unless module == expected do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityStaticCall.uint256Module $(quote resultVar) $(quote selector)
              $(quote numStaticArgs))
            $quotedArgs)
      | some (.staticBool resultVar selector numStaticArgs) =>
          let expected :=
            Compiler.ECM.SolidityStaticCall.boolModule resultVar selector numStaticArgs
          unless module == expected do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityStaticCall.boolModule $(quote resultVar) $(quote selector)
              $(quote numStaticArgs))
            $quotedArgs)
      | some (.staticBytesUint256 resultVar selector) =>
          let expected :=
            Compiler.ECM.SolidityStaticCall.bytesUint256Module resultVar selector
          unless module == expected do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityStaticCall.bytesUint256Module $(quote resultVar) $(quote selector))
            $quotedArgs)
      | some (.staticBytesBool resultVar selector) =>
          let expected :=
            Compiler.ECM.SolidityStaticCall.bytesBoolModule resultVar selector
          unless module == expected do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityStaticCall.bytesBoolModule $(quote resultVar) $(quote selector))
            $quotedArgs)
      | some (.create2 resultVar) =>
          unless module == Compiler.ECM.SolidityCreate2.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityCreate2.module $(quote resultVar)) $quotedArgs)
      | some (.create2Dynamic resultVar) =>
          unless module == Compiler.ECM.SolidityCreate2Dynamic.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityCreate2Dynamic.module $(quote resultVar)) $quotedArgs)
      | some (.log eventName topicCount) =>
          unless module == Compiler.ECM.SolidityLog.module eventName topicCount do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityLog.module $(quote eventName) $(quote topicCount)) $quotedArgs)
      | some (.optionalBoolCall resultVar selector numWordArgs) =>
          unless module ==
              Compiler.ECM.SolidityLowLevelCall.optionalBoolModule resultVar selector numWordArgs do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityLowLevelCall.optionalBoolModule $(quote resultVar)
              $(quote selector) $(quote numWordArgs))
            $quotedArgs)
      | some (.callBytesUint256 resultVar selector) =>
          unless module ==
              Compiler.ECM.SolidityLowLevelCall.bytesUint256Module resultVar selector do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityLowLevelCall.bytesUint256Module $(quote resultVar)
              $(quote selector))
            $quotedArgs)
      | some (.callBytesBool resultVar selector) =>
          unless module ==
              Compiler.ECM.SolidityLowLevelCall.bytesBoolModule resultVar selector do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityLowLevelCall.bytesBoolModule $(quote resultVar)
              $(quote selector))
            $quotedArgs)
      | some (.extCodeSize resultVar) =>
          unless module == Compiler.ECM.SolidityExtCodeSize.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityExtCodeSize.module $(quote resultVar)) $quotedArgs)
      | some (.extCodeHash resultVar) =>
          unless module == Compiler.ECM.SolidityExtCodeHash.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityExtCodeHash.module $(quote resultVar)) $quotedArgs)
      | some (.blockHash resultVar) =>
          unless module == Compiler.ECM.SolidityBlockHash.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityBlockHash.module $(quote resultVar)) $quotedArgs)
      | some (.extCodeCopy resultVar) =>
          unless module == Compiler.ECM.SolidityExtCodeCopy.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.SolidityExtCodeCopy.module $(quote resultVar)) $quotedArgs)
      | some .returnMemory =>
          unless module == Compiler.ECM.SolidityReturnMemory.module do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm Compiler.ECM.SolidityReturnMemory.module $quotedArgs)
      | some .returnRawMemory =>
          unless module == Compiler.ECM.SolidityReturnRawMemory.module do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm Compiler.ECM.SolidityReturnRawMemory.module $quotedArgs)
      | some .rawCalldataCopy =>
          unless module == Compiler.ECM.RawCalldataCopy.module do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm Compiler.ECM.RawCalldataCopy.module $quotedArgs)
      | some (.paddedCalldataInput sizeVar) =>
          unless module == Compiler.ECM.PaddedCalldataInput.module sizeVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.PaddedCalldataInput.module $(quote sizeVar)) $quotedArgs)
      | some .revertMemory =>
          unless module == Compiler.ECM.SolidityRevertMemory.module do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm Compiler.ECM.SolidityRevertMemory.module $quotedArgs)
      | some .invalid =>
          unless module == Compiler.ECM.SolidityInvalid.module do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm Compiler.ECM.SolidityInvalid.module $quotedArgs)
      | some (.yulMemoryCall isStatic resultVar) =>
          unless module == Compiler.ECM.YulMemoryCall.module isStatic resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.YulMemoryCall.module $(quote isStatic) $(quote resultVar)) $quotedArgs)
      | some (.yulMemoryValueCall resultVar) =>
          unless module == Compiler.ECM.YulMemoryValueCall.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.YulMemoryValueCall.module $(quote resultVar)) $quotedArgs)
      | some (.yulMemoryDelegateCall resultVar) =>
          unless module == Compiler.ECM.YulMemoryDelegateCall.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.YulMemoryDelegateCall.module $(quote resultVar)) $quotedArgs)
      | some (.scratchLeftover resultVar) =>
          unless module == Compiler.ECM.YulScratchLeftover.module resultVar do
            throwError "internal: closed ECM metadata differs from its descriptor"
          `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.ECM.YulScratchLeftover.module $(quote resultVar)) $quotedArgs)
      | none => throwError "internal: the importer cannot quote an opaque ECM"
  | .mstore offset value => do
      `(Compiler.CompilationModel.Stmt.mstore $(← quoteExpr offset) $(← quoteExpr value))
  | .tstore offset value => do
      `(Compiler.CompilationModel.Stmt.tstore $(← quoteExpr offset) $(← quoteExpr value))
  | .calldatacopy dest source size => do
      `(Compiler.CompilationModel.Stmt.calldatacopy $(← quoteExpr dest) $(← quoteExpr source) $(← quoteExpr size))
  | .returndataCopy dest source size => do
      `(Compiler.CompilationModel.Stmt.returndataCopy $(← quoteExpr dest) $(← quoteExpr source) $(← quoteExpr size))
  | .panicCode code => do `(Compiler.CompilationModel.Stmt.panicCode $(← quoteExpr code))
  | .forEach name count body => do
      `(Compiler.CompilationModel.Stmt.forEach $(quote name) $(← quoteExpr count)
        $(← list (← body.mapM quoteStmt)))
  | .forEachWhile name count guard body => do
      `(Compiler.CompilationModel.Stmt.forEachWhile $(quote name) $(← quoteExpr count)
        $(← quoteExpr guard) $(← list (← body.mapM quoteStmt)))
  | .letVar x v => do `(Compiler.CompilationModel.Stmt.letVar $(quote x) $(← quoteExpr v))
  | .setStorage x v => do `(Compiler.CompilationModel.Stmt.setStorage $(quote x) $(← quoteExpr v))
  | .setStorageArrayElement f i v => do
      `(Compiler.CompilationModel.Stmt.setStorageArrayElement $(quote f) $(← quoteExpr i) $(← quoteExpr v))
  | .setStructMember f k x v => do
      `(Compiler.CompilationModel.Stmt.setStructMember $(quote f) $(← quoteExpr k) $(quote x) $(← quoteExpr v))
  | .setStructMember2 f k1 k2 x v => do
      `(Compiler.CompilationModel.Stmt.setStructMember2 $(quote f) $(← quoteExpr k1) $(← quoteExpr k2) $(quote x) $(← quoteExpr v))
  | .assignVar x v => do `(Compiler.CompilationModel.Stmt.assignVar $(quote x) $(← quoteExpr v))
  | .ite c t e => do
      `(Compiler.CompilationModel.Stmt.ite $(← quoteExpr c)
        $(← list (← t.mapM quoteStmt)) $(← list (← e.mapM quoteStmt)))
  | .panic code => do `(Compiler.CompilationModel.Stmt.panic $(← quotePanic code))
  | .require condition message => do
      `(Compiler.CompilationModel.Stmt.require $(← quoteExpr condition) $(quote message))
  | .requireError condition name args => do
      `(Compiler.CompilationModel.Stmt.requireError $(← quoteExpr condition) $(quote name)
        $(← list (← args.mapM quoteExpr)))
  | .revertReturndata => `(Compiler.CompilationModel.Stmt.revertReturndata)
  | .revertMemory offset size => do
      `(Compiler.CompilationModel.Stmt.revertMemory $(← quoteExpr offset) $(← quoteExpr size))
  | .stop => `(Compiler.CompilationModel.Stmt.stop)
  | .emit name args => do
      `(Compiler.CompilationModel.Stmt.emit $(quote name) $(← list (← args.mapM quoteExpr)))
  | .returnValues vs => do
      `(Compiler.CompilationModel.Stmt.returnValues $(← list (← vs.mapM quoteExpr)))
  | .returnBytes name =>
      `(Compiler.CompilationModel.Stmt.returnBytes $(quote name))
  | .setImmutable name value => do
      `(Compiler.CompilationModel.Stmt.setImmutable $(quote name) $(← quoteExpr value))
  | _ => throwError "internal: the importer cannot quote this statement"

private def quoteKey : MappingKeyType → m Term
  | .bytes32 => `(Compiler.CompilationModel.MappingKeyType.bytes32)
  | .address => `(Compiler.CompilationModel.MappingKeyType.address)
  | .uint256 => `(Compiler.CompilationModel.MappingKeyType.uint256)

private def quoteMember (s : StructMember) : m Term := do
  let ty ← match s.ty with
    | .uint256 => `(Compiler.CompilationModel.StructMemberType.uint256)
    | .uint16 => `(Compiler.CompilationModel.StructMemberType.uint16)
    | t => throwError "internal: the importer cannot quote {repr t}"
  let packed ← match s.packed with
    | none => `(none)
    | some p => `(some ({ offset := $(quote p.offset), width := $(quote p.width) } :
        Compiler.CompilationModel.PackedBits))
  `(({ name := $(quote s.name), ty := $ty, wordOffset := $(quote s.wordOffset), packed := $packed } :
      Compiler.CompilationModel.StructMember))

def quoteField (f : Field) : m Term := do
  unless f.aliasSlots.isEmpty do
    throwError "internal: field {f.name} has settings the importer does not emit"
  let packed ← match f.packedBits with
    | none => `(none)
    | some p => `(some ({ offset := $(quote p.offset), width := $(quote p.width) } : Compiler.CompilationModel.PackedBits))
  let ty ← match f.ty with
    | .uint256 => `(Compiler.CompilationModel.FieldType.uint256)
    | .mappingStruct k ms => do
        `(Compiler.CompilationModel.FieldType.mappingStruct $(← quoteKey k) $(← list (← ms.mapM quoteMember)))
    | .mappingStruct2 k1 k2 ms => do
        `(Compiler.CompilationModel.FieldType.mappingStruct2 $(← quoteKey k1) $(← quoteKey k2)
          $(← list (← ms.mapM quoteMember)))
    | t => throwError "internal: the importer cannot quote {repr t}"
  `(({ name := $(quote f.name), ty := $ty, slot := $(← optNat f.slot), isTransient := $(quote f.isTransient), packedBits := $packed } : Compiler.CompilationModel.Field))

partial def quoteParamType : ParamType → m Term
  | .uint256 => `(Compiler.CompilationModel.ParamType.uint256)
  | .int256 => `(Compiler.CompilationModel.ParamType.int256)
  | .address => `(Compiler.CompilationModel.ParamType.address)
  | .bytes32 => `(Compiler.CompilationModel.ParamType.bytes32)
  | .bytes => `(Compiler.CompilationModel.ParamType.bytes)
  | .string => `(Compiler.CompilationModel.ParamType.string)
  | .bool => `(Compiler.CompilationModel.ParamType.bool)
  | .uintN n => `(Compiler.CompilationModel.ParamType.uintN $(quote n))
  | .intN n => `(Compiler.CompilationModel.ParamType.intN $(quote n))
  | .bytesN n => `(Compiler.CompilationModel.ParamType.bytesN $(quote n))
  | .array elem => do
      `(Compiler.CompilationModel.ParamType.array $(← quoteParamType elem))
  | .tuple types => do
      `(Compiler.CompilationModel.ParamType.tuple $(← list (← types.mapM quoteParamType)))
  | .fixedArray elem n => do
      `(Compiler.CompilationModel.ParamType.fixedArray $(← quoteParamType elem) $(quote n))
  | t => throwError "internal: the importer cannot quote {repr t}"

/-- Quote a function built by the importer. Only the fields it sets are
emitted; `quoteModel` callers check the round trip against the value. -/
def quoteFunction (f : FunctionSpec) : m Term := do
  let abiDecoding ← match f.abiDecoding with
    | .standard => `(Compiler.CompilationModel.ExternalAbiDecoding.standard)
    | .explicitPrelude => `(Compiler.CompilationModel.ExternalAbiDecoding.explicitPrelude)
  let params ← f.params.mapM fun p => do
    `(({ name := $(quote p.name), ty := $(← quoteParamType p.ty) } : Compiler.CompilationModel.Param))
  let obligations ← f.localObligations.mapM fun obligation => do
    let status ← match obligation.proofStatus with
      | .proved => `(Compiler.ProofStatus.proved)
      | .assumed => `(Compiler.ProofStatus.assumed)
      | .unchecked => `(Compiler.ProofStatus.unchecked)
    `(({ name := $(quote obligation.name), obligation := $(quote obligation.obligation),
         proofStatus := $status } : Compiler.CompilationModel.LocalObligation))
  let body ← list (← f.body.mapM quoteStmt)
  let returns ← list (← f.returns.mapM quoteParamType)
  -- `isPayable` is written only when set, so a nonpayable root quotes as before.
  if f.isPayable then
    `(({ name := $(quote f.name), params := $(← list params), abiDecoding := $abiDecoding, returnType := none,
         returns := $returns, isView := $(quote f.isView), isPayable := true,
         allowPostInteractionWrites := $(quote f.allowPostInteractionWrites),
         reentrancyTrusted := $(quote f.reentrancyTrusted),
         reentrancyAdversarial := $(quote f.reentrancyAdversarial),
         body := $body, localObligations := $(← list obligations) } : Compiler.CompilationModel.FunctionSpec))
  else
    `(({ name := $(quote f.name), params := $(← list params), abiDecoding := $abiDecoding, returnType := none,
         returns := $returns, isView := $(quote f.isView),
         allowPostInteractionWrites := $(quote f.allowPostInteractionWrites),
         reentrancyTrusted := $(quote f.reentrancyTrusted),
         reentrancyAdversarial := $(quote f.reentrancyAdversarial),
         body := $body, localObligations := $(← list obligations) } : Compiler.CompilationModel.FunctionSpec))

def quoteModel (model : CompilationModel) : m Term := do
  let events ← model.events.mapM fun event => do
    let params ← event.params.mapM fun parameter => do
      let kind ← match parameter.kind with
        | .indexed => `(Compiler.CompilationModel.EventParamKind.indexed)
        | .unindexed => `(Compiler.CompilationModel.EventParamKind.unindexed)
      `(({ name := $(quote parameter.name), ty := $(← quoteParamType parameter.ty),
           kind := $kind } : Compiler.CompilationModel.EventParam))
    `(({ name := $(quote event.name), params := $(← list params) } : Compiler.CompilationModel.EventDef))
  let errors ← model.errors.mapM fun error => do
    `(({ name := $(quote error.name), params := $(← list (← error.params.mapM quoteParamType)) } :
       Compiler.CompilationModel.ErrorDef))
  let immutables ← model.immutables.mapM fun imm => do
    `(({ name := $(quote imm.name), ty := $(← quoteParamType imm.ty), init := $(← quoteExpr imm.init) } :
       Compiler.CompilationModel.ImmutableSpec))
  -- The importer only synthesizes a constructor that installs unknown immutables.
  let ctor ← match model.constructor with
    | none => `(none)
    | some c => do
        unless c.localObligations.isEmpty && !c.isPayable do
          throwError "internal: the importer cannot quote this constructor"
        let params ← c.params.mapM fun p => do
          `(({ name := $(quote p.name), ty := $(← quoteParamType p.ty) } : Compiler.CompilationModel.Param))
        `(some ({ params := $(← list params), body := $(← list (← c.body.mapM quoteStmt)) } :
            Compiler.CompilationModel.ConstructorSpec))
  `(({ name := $(quote model.name), constructor := $ctor, immutables := $(← list immutables),
       errors := $(← list errors), events := $(← list events),
       fields := $(← list (← model.fields.mapM quoteField)),
       functions := $(← list (← model.functions.mapM quoteFunction)) } :
      Compiler.CompilationModel.CompilationModel))

private def strings (xs : List String) : m Term := list (xs.map quote)

def quoteReport (r : ImportReport) : m Term := do
  let fn (f : ImportedFunction) : m Term := do
    `(({ contract := $(quote f.contract), name := $(quote f.name), declId := $(quote f.declId),
         paramTypes := $(← strings f.paramTypes) } : Compiler.CompilationModel.SolidityImport.ImportedFunction))
  let proj (p : ParamProjection) : m Term := do
    `(({ function := $(quote p.function), parameter := $(quote p.parameter), member := $(quote p.member),
         structName := $(quote p.structName),
         headWord := $(quote p.headWord), modelParam := $(quote p.modelParam),
         ignoredMembers := $(← strings p.ignoredMembers) } :
        Compiler.CompilationModel.SolidityImport.ParamProjection))
  let cert (c : CertifiedDispatch) : m Term := do
    let pairs ← c.ordinary.mapM fun (entry : CertifiedEntry) =>
      `(({ name := $(quote entry.name), selector := $(quote entry.selector),
           isPayable := $(quote entry.isPayable) } :
          Compiler.CompilationModel.SolidityImport.CertifiedEntry))
    let pay ← match c.fallbackPayable with
      | some p => `(some $(quote p))
      | none => `(none)
    `(({ ordinary := $(← list pairs), fallbackPayable := $pay } :
        Compiler.CompilationModel.SolidityImport.CertifiedDispatch))
  let certified ← match r.certifiedDispatch with
    | some c => `(some $(← cert c))
    | none => `(none)
  let opq (o : OpaqueMember) : m Term := do
    `(({ field := $(quote o.field), name := $(quote o.name), solcType := $(quote o.solcType),
         wordOffset := $(quote o.wordOffset), byteOffset := $(quote o.byteOffset) } :
        Compiler.CompilationModel.SolidityImport.OpaqueMember))
  let deployment (d : UnmodelledDeployment) : m Term := do
    `(({ file := $(quote d.file), line := $(quote d.line), column := $(quote d.column),
         kind := $(quote d.kind), contract := $(quote d.contract), reason := $(quote d.reason) } :
        Compiler.CompilationModel.SolidityImport.UnmodelledDeployment))
  let status (st : FunctionStatus) : m Term := do
    let proof ← match st.compilerProof with
      | .unavailable reason =>
        `(Compiler.CompilationModel.SolidityImport.CompilerProofStatus.unavailable $(quote reason))
    let construct (c : UnsupportedConstruct) : m Term := do
      `(({ file := $(quote c.file), line := $(quote c.line), column := $(quote c.column),
           kind := $(quote c.kind), reason := $(quote c.reason), closure := $(← strings c.closure),
           followOn := $(quote c.followOn) } :
          Compiler.CompilationModel.SolidityImport.UnsupportedConstruct))
    let shortcut (u : ShortcutUse) : m Term := do
      `(({ fingerprintName := $(quote u.fingerprintName), fingerprint := $(quote u.fingerprint),
           lowering := $(quote u.lowering), file := $(quote u.file), line := $(quote u.line),
           column := $(quote u.column) } :
          Compiler.CompilationModel.SolidityImport.ShortcutUse))
    let linked (u : LinkedLibraryCall) : m Term := do
      `(({ library := $(quote u.library), function := $(quote u.function),
           declId := $(quote u.declId), file := $(quote u.file), line := $(quote u.line),
           column := $(quote u.column) } :
          Compiler.CompilationModel.SolidityImport.LinkedLibraryCall))
    `(({ function := $(quote st.function), denoteCovered := $(quote st.denoteCovered),
         compilerProof := $proof, unsupported := $(← list (← st.unsupported.mapM construct)),
         shortcuts := $(← list (← st.shortcuts.mapM shortcut)),
         linkedLibraryCalls := $(← list (← st.linkedLibraryCalls.mapM linked)) } :
        Compiler.CompilationModel.SolidityImport.FunctionStatus))
  `(({ importerVersion := $(quote r.importerVersion), solcLongVersion := $(quote r.solcLongVersion),
       solcSha256 := $(quote r.solcSha256), settingsJson := $(quote r.settingsJson),
       sourceDigest := $(quote r.sourceDigest), contract := $(quote r.contract),
       roots := $(← strings r.roots),
       functions := $(← list (← r.functions.mapM status)),
       includedFunctions := $(← list (← r.includedFunctions.mapM fn)),
       excludedFunctions := $(← list (← r.excludedFunctions.mapM fn)),
       projections := $(← list (← r.projections.mapM proj)),
       storageFields := $(← strings r.storageFields),
       storageKeys := $(← list (← r.storageKeys.mapM fun (f, ks) => do `(($(quote f), $(← strings ks))))),
       opaqueMembers := $(← list (← r.opaqueMembers.mapM opq)),
       observesPanicPayload := $(quote r.observesPanicPayload),
       inferredRemappings := $(← strings r.inferredRemappings),
       remappingScan := $(quote r.remappingScan), certifiedDispatch := $certified,
       unmodelledDeployment := $(← list (← r.unmodelledDeployment.mapM deployment)) } :
      Compiler.CompilationModel.SolidityImport.ImportReport))

end Compiler.CompilationModel.SolidityImport
