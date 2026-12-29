import Compiler.CompilationModel.Types
import Compiler.CompilationModel.EcmAxiomCollection
import Compiler.Json
import Compiler.ProofStatus
import Lean.Environment
import Lean.Util.FoldConsts

namespace Compiler.CompilationModel

open Compiler.Json

private def dedupPreserve (items : List String) : List String :=
  items.foldl (fun (acc : List String) item => if acc.contains item then acc else acc ++ [item]) []

private def dedupExternalFunctions (items : List ExternalFunction) : List ExternalFunction :=
  items.foldl
    (fun (acc : List ExternalFunction) item => if acc.any (fun prev => prev.name = item.name) then acc else acc ++ [item])
    []

private def dedupLocalObligations (items : List LocalObligation) : List LocalObligation :=
  items.foldl
    (fun (acc : List LocalObligation) item => if acc.any (fun prev => prev.name = item.name) then acc else acc ++ [item])
    []

private def proofStatusFromIntrinsicString : String → Compiler.ProofStatus
  | "proved" => .proved
  | "unchecked" => .unchecked
  | _ => .assumed

private def intrinsicTemplateObligation
    (entry : String × String × String) : LocalObligation :=
  { name := entry.1
    proofStatus := proofStatusFromIntrinsicString entry.2.1
    obligation := entry.2.2 }

private def collectTemplateIntrinsicObligationsFromExpr (expr : Expr) :
    List LocalObligation :=
  let here :=
    match expr with
    | .intrinsic _ (.template _ _ _ obligations) _ _ =>
        obligations.map intrinsicTemplateObligation
    | _ => []
  here ++ expr.children.attach.flatMap (fun ⟨child, hchild⟩ =>
    have := Expr.children_sizeOf_lt expr child hchild
    collectTemplateIntrinsicObligationsFromExpr child)
termination_by sizeOf expr

private def collectTemplateIntrinsicObligationsFromMetadata
    (md : StmtMetadata) : List LocalObligation :=
  md.subexpressions.flatMap collectTemplateIntrinsicObligationsFromExpr

private def dedupEcmModules (items : List ECM.ExternalCallModule) : List ECM.ExternalCallModule :=
  items.foldl (fun (acc : List ECM.ExternalCallModule) item => if acc.contains item then acc else acc ++ [item]) []

def collectLowLevelExprMechanics : Expr → List String
  | .intrinsic _ (.builtin "create2") _ args =>
      ["create2"] ++ args.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .intrinsic _ (.builtin "extcodecopy") _ args =>
      ["extcodecopy"] ++ args.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .intrinsic _ (.builtin "codecopy") _ args =>
      ["codecopy"] ++ args.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .intrinsic _ _ _ args =>
      args.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .call gas target value inOffset inSize outOffset outSize =>
      ["call"] ++ collectLowLevelExprMechanics gas ++ collectLowLevelExprMechanics target ++
        collectLowLevelExprMechanics value ++ collectLowLevelExprMechanics inOffset ++
        collectLowLevelExprMechanics inSize ++ collectLowLevelExprMechanics outOffset ++
        collectLowLevelExprMechanics outSize
  | .staticcall gas target inOffset inSize outOffset outSize =>
      ["staticcall"] ++ collectLowLevelExprMechanics gas ++ collectLowLevelExprMechanics target ++
        collectLowLevelExprMechanics inOffset ++ collectLowLevelExprMechanics inSize ++
        collectLowLevelExprMechanics outOffset ++ collectLowLevelExprMechanics outSize
  | .delegatecall gas target inOffset inSize outOffset outSize =>
      ["delegatecall"] ++ collectLowLevelExprMechanics gas ++ collectLowLevelExprMechanics target ++
        collectLowLevelExprMechanics inOffset ++ collectLowLevelExprMechanics inSize ++
        collectLowLevelExprMechanics outOffset ++ collectLowLevelExprMechanics outSize
  | .returndataSize =>
      ["returndataSize"]
  | .blobbasefee =>
      ["blobbasefee"]
  | .tload offset =>
      ["tload"] ++ collectLowLevelExprMechanics offset
  | .returndataOptionalBoolAt outOffset =>
      ["returndataOptionalBoolAt"] ++ collectLowLevelExprMechanics outOffset
  | .mapping _ key
  | .mappingWord _ key _
  | .mappingPackedWord _ key _ _
  | .structMember _ key _ =>
      collectLowLevelExprMechanics key
  | .mappingChain _ keys =>
      keys.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .mapping2 _ key1 key2
  | .mapping2Word _ key1 key2 _
  | .structMember2 _ key1 key2 _ =>
      collectLowLevelExprMechanics key1 ++ collectLowLevelExprMechanics key2
  | .mappingUint _ key
  | .storageArrayElement _ key
  | .arrayElement _ key
  | .memoryArrayElement _ key
  | .arrayElementWord _ key _ _
  | .arrayElementDynamicWord _ key _
  | .arrayElementDynamicDataOffset _ key
  | .arrayElementDynamicMemberLength _ key _
  | .arrayElementDynamicMemberDataOffset _ key _
  | .paramDynamicMemberElement _ _ key =>
      collectLowLevelExprMechanics key
  | .arrayElementDynamicMemberElement _ key _ innerKey =>
      collectLowLevelExprMechanics key ++ collectLowLevelExprMechanics innerKey
  | .mload key =>
      ["mload"] ++ collectLowLevelExprMechanics key
  | .calldataload key =>
      ["calldataload"] ++ collectLowLevelExprMechanics key
  | .extcodesize key =>
      ["extcodesize"] ++ collectLowLevelExprMechanics key
  | .keccak256 offset size =>
      collectLowLevelExprMechanics offset ++ collectLowLevelExprMechanics size
  | .externalCall _ args =>
      ["externalCall"] ++ args.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .internalCall _ args
  | .adtConstruct _ _ args | .abiLiteral args =>
      args.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectLowLevelExprMechanics child)
  | .forkIfAtLeast _ thenExpr elseExpr =>
      collectLowLevelExprMechanics thenExpr ++ collectLowLevelExprMechanics elseExpr
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .gt a b | .sgt a b | .lt a b | .slt a b | .ge a b | .le a b
  | .logicalAnd a b | .logicalOr a b
  | .wMulDown a b | .wDivUp a b | .min a b | .max a b | .ceilDiv a b =>
      collectLowLevelExprMechanics a ++ collectLowLevelExprMechanics b
  | .mulDivDown a b c | .mulDivUp a b c
  | .mulDiv512Down a b c | .mulDiv512Up a b c =>
      collectLowLevelExprMechanics a ++ collectLowLevelExprMechanics b ++ collectLowLevelExprMechanics c
  | .bitNot a | .logicalNot a =>
      collectLowLevelExprMechanics a
  | .ite cond thenVal elseVal =>
      collectLowLevelExprMechanics cond ++ collectLowLevelExprMechanics thenVal ++ collectLowLevelExprMechanics elseVal
  | .literal _ | .param _ | .constructorArg _ | .immutable _
  | .storage _ | .storageAddr _
  | .caller | .contractAddress | .txOrigin | .chainid | .msgValue | .selfBalance
  | .blockTimestamp | .blockNumber | .baseFee | .gasPrice | .calldatasize
  | .localVar _ | .arrayLength _ | .memoryArrayLength _
  | .paramDynamicHeadWord _ _ | .paramDynamicMemberLength _ _
  | .paramDynamicMemberDataOffset _ _ | .paramDynamicStaticComposite _ _
  | .storageArrayLength _ | .dynamicBytesEq _ _
  | .adtTag _ _ | .adtField _ _ _ _ _ =>
      []
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals try (have h := List.sizeOf_lt_of_mem hchild; simp at h ⊢; omega)
  all_goals omega

private partial def collectAxiomatizedExprPrimitives : Expr → List String
  | .intrinsic _ _ _ args =>
      args.flatMap collectAxiomatizedExprPrimitives
  | .keccak256 offset size =>
      ["keccak256"] ++ collectAxiomatizedExprPrimitives offset ++ collectAxiomatizedExprPrimitives size
  | .call gas target value inOffset inSize outOffset outSize =>
      collectAxiomatizedExprPrimitives gas ++ collectAxiomatizedExprPrimitives target ++
        collectAxiomatizedExprPrimitives value ++ collectAxiomatizedExprPrimitives inOffset ++
        collectAxiomatizedExprPrimitives inSize ++ collectAxiomatizedExprPrimitives outOffset ++
        collectAxiomatizedExprPrimitives outSize
  | .staticcall gas target inOffset inSize outOffset outSize =>
      collectAxiomatizedExprPrimitives gas ++ collectAxiomatizedExprPrimitives target ++
        collectAxiomatizedExprPrimitives inOffset ++ collectAxiomatizedExprPrimitives inSize ++
        collectAxiomatizedExprPrimitives outOffset ++ collectAxiomatizedExprPrimitives outSize
  | .delegatecall gas target inOffset inSize outOffset outSize =>
      collectAxiomatizedExprPrimitives gas ++ collectAxiomatizedExprPrimitives target ++
        collectAxiomatizedExprPrimitives inOffset ++ collectAxiomatizedExprPrimitives inSize ++
        collectAxiomatizedExprPrimitives outOffset ++ collectAxiomatizedExprPrimitives outSize
  | .returndataOptionalBoolAt outOffset
  | .mload outOffset
  | .tload outOffset
  | .calldataload outOffset
  | .extcodesize outOffset =>
      collectAxiomatizedExprPrimitives outOffset
  | .mapping _ key
  | .mappingWord _ key _
  | .mappingPackedWord _ key _ _
  | .structMember _ key _ =>
      collectAxiomatizedExprPrimitives key
  | .mappingChain _ keys =>
      keys.flatMap collectAxiomatizedExprPrimitives
  | .mapping2 _ key1 key2
  | .mapping2Word _ key1 key2 _
  | .structMember2 _ key1 key2 _ =>
      collectAxiomatizedExprPrimitives key1 ++ collectAxiomatizedExprPrimitives key2
  | .mappingUint _ key
  | .storageArrayElement _ key
  | .arrayElement _ key
  | .memoryArrayElement _ key
  | .arrayElementWord _ key _ _
  | .arrayElementDynamicWord _ key _
  | .arrayElementDynamicDataOffset _ key
  | .arrayElementDynamicMemberLength _ key _
  | .arrayElementDynamicMemberDataOffset _ key _
  | .paramDynamicMemberElement _ _ key =>
      collectAxiomatizedExprPrimitives key
  | .arrayElementDynamicMemberElement _ key _ innerKey =>
      collectAxiomatizedExprPrimitives key ++ collectAxiomatizedExprPrimitives innerKey
  | .externalCall _ args
  | .internalCall _ args
  | .adtConstruct _ _ args | .abiLiteral args =>
      args.flatMap collectAxiomatizedExprPrimitives
  | .forkIfAtLeast _ thenExpr elseExpr =>
      collectAxiomatizedExprPrimitives thenExpr ++ collectAxiomatizedExprPrimitives elseExpr
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .gt a b | .sgt a b | .lt a b | .slt a b | .ge a b | .le a b
  | .logicalAnd a b | .logicalOr a b
  | .wMulDown a b | .wDivUp a b | .min a b | .max a b | .ceilDiv a b =>
      collectAxiomatizedExprPrimitives a ++ collectAxiomatizedExprPrimitives b
  | .mulDivDown a b c | .mulDivUp a b c
  | .mulDiv512Down a b c | .mulDiv512Up a b c =>
      collectAxiomatizedExprPrimitives a ++ collectAxiomatizedExprPrimitives b ++ collectAxiomatizedExprPrimitives c
  | .bitNot a | .logicalNot a =>
      collectAxiomatizedExprPrimitives a
  | .ite cond thenVal elseVal =>
      collectAxiomatizedExprPrimitives cond ++ collectAxiomatizedExprPrimitives thenVal ++
        collectAxiomatizedExprPrimitives elseVal
  | _ =>
      []

private def collectLowLevelMechanicsFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve <|
    Stmt.foldList
      (fun acc _ md =>
        acc ++ md.lowLevelMechanics.map LowLevelMechanic.toReportString ++
          (md.subexpressions.flatMap collectLowLevelExprMechanics).filter (· != "externalCall"))
      []
      stmts

/-- A module that runs a `DELEGATECALL` through the closed `YulMemoryDelegateCall` transport:
Solidity `target.delegatecall(data)`, inline-assembly `delegatecall(...)`, the whole-calldata
forwarding delegate and `address(this).delegatecall(data)`. Recognised by the module's byte
transport, and by its name as a fallback, so it is flagged whatever the target. The self form is
flagged too: the model dispatches it to this contract's own entry points, which is exact only
when the executing account's code is this contract, and that is what a proxy deployment breaks. -/
def isYulMemoryDelegateCallModule (mod : ECM.ExternalCallModule) : Bool :=
  (match mod.byteTransport with
   | some (.yulMemoryDelegateCall _) => true
   | _ => false) ||
    mod.name == "yulMemoryDelegateCall"

private def lowLevelMechanicsFromEcmModule (mod : ECM.ExternalCallModule) : List String :=
  if isYulMemoryDelegateCallModule mod then
    ["delegatecall"]
  else
    match mod.name with
    | "create2Deploy" => ["create2"]
    | "sstore2ReadCode" => ["extcodecopy"]
    | _ => []

private def collectLowLevelMechanicsFromEcmModules (modules : List ECM.ExternalCallModule) : List String :=
  dedupPreserve (modules.flatMap lowLevelMechanicsFromEcmModule)

private def collectUsedEcmModulesFromStmts (stmts : List Stmt) : List ECM.ExternalCallModule :=
  dedupEcmModules <|
    Stmt.foldList
      (fun (acc : List ECM.ExternalCallModule) stmt _ =>
        match stmt with
        | .ecm mod _ => acc ++ [mod]
        | _ => acc)
      []
      stmts

private def collectAxiomatizedPrimitivesFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve <|
    Stmt.foldList
      (fun acc _ md => acc ++ md.subexpressions.flatMap collectAxiomatizedExprPrimitives)
      []
      stmts

private def isUnsafeBoundaryMechanic (mechanic : String) : Bool :=
  match mechanic with
  | "call" | "staticcall" | "delegatecall"
  | "returndataSize" | "returndataCopy" | "revertReturndata" | "returnReturndata"
  | "returndataOptionalBoolAt"
  | "mload" | "mstore" | "calldataload" | "calldatacopy" | "codecopy"
  | "extcodesize" | "extcodecopy" | "create2" | "tload" | "tstore" => true
  | _ => false

/-- Collect assembly-shaped low-level mechanics that require an explicit local obligation. -/
def collectUnsafeBoundaryMechanicsFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve ((collectLowLevelMechanicsFromStmts stmts).filter isUnsafeBoundaryMechanic)

/-- Like `collectLowLevelMechanicsFromStmts` but skips `unsafeBlock` bodies —
    returns only mechanics that appear *outside* any `unsafe` wrapper. -/
private def collectUnguardedLowLevelStmtMechanics : Stmt → List String
  | .letVar _ value
  | .assignVar _ value
  | .setStorage _ value
  | .setStorageAddr _ value
  | .setImmutable _ value
  | .setStorageWord _ _ value
  | .storageArrayPush _ value
  | .return value
  | .require value _ =>
      collectLowLevelExprMechanics value
  | .setStorageArrayElement _ index value =>
      collectLowLevelExprMechanics index ++ collectLowLevelExprMechanics value
  | .storageArrayPop _ =>
      []
  | .requireError cond _ args =>
      collectLowLevelExprMechanics cond ++ args.flatMap collectLowLevelExprMechanics
  | .revertError _ args =>
      args.flatMap collectLowLevelExprMechanics
  | .panicCode code =>
      collectLowLevelExprMechanics code
  | .panic _ =>
      []
  | .mstore offset value =>
      ["mstore"] ++ collectLowLevelExprMechanics offset ++ collectLowLevelExprMechanics value
  | .tstore offset value =>
      ["tstore"] ++ collectLowLevelExprMechanics offset ++ collectLowLevelExprMechanics value
  | .calldatacopy destOffset sourceOffset size =>
      ["calldatacopy"] ++ collectLowLevelExprMechanics destOffset ++
        collectLowLevelExprMechanics sourceOffset ++ collectLowLevelExprMechanics size
  | .returndataCopy destOffset sourceOffset size =>
      ["returndataCopy"] ++ collectLowLevelExprMechanics destOffset ++ collectLowLevelExprMechanics sourceOffset ++ collectLowLevelExprMechanics size
  | .revertEmpty => []
  | .revertMemory offset size =>
      collectLowLevelExprMechanics offset ++ collectLowLevelExprMechanics size
  | .revertReturndata =>
      ["revertReturndata"]
  | .returnReturndata =>
      ["returnReturndata"]
  | .setMapping _ key value
  | .setMappingWord _ key _ value
  | .setMappingPackedWord _ key _ _ value
  | .setMappingUint _ key value
  | .setStructMember _ key _ value =>
      collectLowLevelExprMechanics key ++ collectLowLevelExprMechanics value
  | .setMappingChain _ keys value =>
      keys.flatMap collectLowLevelExprMechanics ++ collectLowLevelExprMechanics value
  | .setMapping2 _ key1 key2 value
  | .setMapping2Word _ key1 key2 _ value
  | .setStructMember2 _ key1 key2 _ value =>
      collectLowLevelExprMechanics key1 ++ collectLowLevelExprMechanics key2 ++ collectLowLevelExprMechanics value
  | .ite cond thenBr elseBr =>
      collectLowLevelExprMechanics cond ++ thenBr.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectUnguardedLowLevelStmtMechanics child) ++ elseBr.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectUnguardedLowLevelStmtMechanics child)
  | .forEach _ count body =>
      collectLowLevelExprMechanics count ++ body.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectUnguardedLowLevelStmtMechanics child)
  | .forEachSetBit _ bitmap body =>
      collectLowLevelExprMechanics bitmap ++ body.attach.flatMap (fun ⟨child, hchild⟩ =>
        have := List.sizeOf_lt_of_mem hchild
        collectUnguardedLowLevelStmtMechanics child)
  | .forEachWhile _ count guard body =>
      collectLowLevelExprMechanics count ++ collectLowLevelExprMechanics guard ++
        body.attach.flatMap (fun ⟨child, hchild⟩ =>
          have := List.sizeOf_lt_of_mem hchild
          collectUnguardedLowLevelStmtMechanics child)
  | .unsafeBlock _ _ =>
      []
  | .matchAdt _ scrutinee branches =>
      collectLowLevelExprMechanics scrutinee ++
        branches.attach.flatMap fun ⟨(_, _, body), hbranch⟩ =>
          body.attach.flatMap fun ⟨child, hchild⟩ =>
            have := And.intro (List.sizeOf_lt_of_mem hbranch) (List.sizeOf_lt_of_mem hchild)
            collectUnguardedLowLevelStmtMechanics child
  | .emit _ args
  | .internalCall _ args
  | .externalCallBind _ _ args | .tryExternalCallBind _ _ _ args
  | .returnValues args
  | .ecm _ args
  | .internalCallAssign _ _ args =>
      args.flatMap collectLowLevelExprMechanics
  | .rawLog topics dataOffset dataSize =>
      topics.flatMap collectLowLevelExprMechanics ++ collectLowLevelExprMechanics dataOffset ++ collectLowLevelExprMechanics dataSize
  | .unsafeYul _ =>
      []
  | .returnArray _
  | .returnBytes _
  | .returnStorageWords _
  | .stop =>
      []
  | .returnCodeData pointer =>
      "runtime introspection: extcodesize/extcodecopy returnCodeData" ::
        collectLowLevelExprMechanics pointer
termination_by stmt => sizeOf stmt
decreasing_by
  all_goals simp_wf
  all_goals have hc := List.sizeOf_lt_of_mem hchild
  all_goals try (have hb := List.sizeOf_lt_of_mem hbranch; simp at hb hc ⊢; omega)
  all_goals simp at hc ⊢
  all_goals omega

private def collectUnguardedLowLevelMechanicsFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve (stmts.flatMap collectUnguardedLowLevelStmtMechanics)

/-- Collect unsafe boundary mechanics that appear *outside* any `unsafe "reason" do` block.
    Operations inside `unsafe` blocks are considered documented and do not require
    `local_obligations`. -/
def collectUnguardedUnsafeBoundaryMechanicsFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve ((collectUnguardedLowLevelMechanicsFromStmts stmts).filter isUnsafeBoundaryMechanic)

private def collectUnsafeBlockReasonsFromStmts (stmts : List Stmt) : List String :=
  Stmt.foldList (fun acc _ md => acc ++ md.unsafeReasons) [] stmts

/-- Collect all `unsafe "reason" do` block reasons used by a spec. -/
def collectUnsafeBlockReasons (spec : CompilationModel) : List String :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectUnsafeBlockReasonsFromStmts allStmts

private def isLinearMemoryMechanic (mechanic : String) : Bool :=
  match mechanic with
  | "mload" | "mstore" | "calldatacopy" | "codecopy" | "extcodecopy"
  | "returndataCopy" | "returndataOptionalBoolAt" => true
  | _ => false

private def collectLinearMemoryMechanicsFromMechanics (mechanics : List String) : List String :=
  dedupPreserve (mechanics.filter isLinearMemoryMechanic)

private def isProxyUpgradeabilityMechanic (mechanic : String) : Bool :=
  match mechanic with
  | "delegatecall" => true
  | _ => false

private def collectProxyUpgradeabilityMechanicsFromMechanics (mechanics : List String) : List String :=
  dedupPreserve (mechanics.filter isProxyUpgradeabilityMechanic)

private partial def collectEventEmissionExprMechanics : Expr → List String
  | .externalCall _ args
  | .internalCall _ args =>
      args.flatMap collectEventEmissionExprMechanics
  | .call gas target value inOffset inSize outOffset outSize =>
      collectEventEmissionExprMechanics gas ++ collectEventEmissionExprMechanics target ++
        collectEventEmissionExprMechanics value ++ collectEventEmissionExprMechanics inOffset ++
        collectEventEmissionExprMechanics inSize ++ collectEventEmissionExprMechanics outOffset ++
        collectEventEmissionExprMechanics outSize
  | .staticcall gas target inOffset inSize outOffset outSize
  | .delegatecall gas target inOffset inSize outOffset outSize =>
      collectEventEmissionExprMechanics gas ++ collectEventEmissionExprMechanics target ++
        collectEventEmissionExprMechanics inOffset ++ collectEventEmissionExprMechanics inSize ++
        collectEventEmissionExprMechanics outOffset ++ collectEventEmissionExprMechanics outSize
  | .returndataOptionalBoolAt outOffset
  | .mload outOffset
  | .tload outOffset
  | .calldataload outOffset
  | .extcodesize outOffset =>
      collectEventEmissionExprMechanics outOffset
  | .keccak256 offset size =>
      collectEventEmissionExprMechanics offset ++ collectEventEmissionExprMechanics size
  | .mapping _ key
  | .mappingWord _ key _
  | .mappingPackedWord _ key _ _
  | .structMember _ key _ =>
      collectEventEmissionExprMechanics key
  | .mapping2 _ key1 key2
  | .mapping2Word _ key1 key2 _
  | .structMember2 _ key1 key2 _ =>
      collectEventEmissionExprMechanics key1 ++ collectEventEmissionExprMechanics key2
  | .mappingChain _ keys =>
      keys.flatMap collectEventEmissionExprMechanics
  | .mappingUint _ key
  | .arrayElement _ key
  | .memoryArrayElement _ key
  | .arrayElementWord _ key _ _
  | .arrayElementDynamicWord _ key _
  | .arrayElementDynamicMemberLength _ key _ =>
      collectEventEmissionExprMechanics key
  | .arrayElementDynamicMemberElement _ key _ innerKey =>
      collectEventEmissionExprMechanics key ++ collectEventEmissionExprMechanics innerKey
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .gt a b | .sgt a b | .lt a b | .slt a b | .ge a b | .le a b
  | .logicalAnd a b | .logicalOr a b
  | .wMulDown a b | .wDivUp a b | .min a b | .max a b | .ceilDiv a b =>
      collectEventEmissionExprMechanics a ++ collectEventEmissionExprMechanics b
  | .mulDivDown a b c | .mulDivUp a b c
  | .mulDiv512Down a b c | .mulDiv512Up a b c =>
      collectEventEmissionExprMechanics a ++ collectEventEmissionExprMechanics b ++
        collectEventEmissionExprMechanics c
  | .bitNot a | .logicalNot a =>
      collectEventEmissionExprMechanics a
  | .ite cond thenVal elseVal =>
      collectEventEmissionExprMechanics cond ++ collectEventEmissionExprMechanics thenVal ++
        collectEventEmissionExprMechanics elseVal
  | _ =>
      []

private def collectEventEmissionMechanicsFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve <|
    Stmt.foldList
      (fun acc stmt md =>
        let direct :=
          match stmt with
          | .rawLog _ _ _ => ["rawLog"]
          | .unsafeYul fragment => if fragment.mechanics.contains .rawLog then ["rawLog"] else []
          | _ => []
        acc ++ direct ++ md.subexpressions.flatMap collectEventEmissionExprMechanics)
      []
      stmts

/-- Collect not-modeled raw event-emission mechanics used by a spec. -/
def collectEventEmissionMechanics (spec : CompilationModel) : List String :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectEventEmissionMechanicsFromStmts allStmts

private def isDeniedLowLevelMechanic (mechanic : String) : Bool :=
  match mechanic with
  | "call" | "staticcall" | "delegatecall" | "create2" | "codecopy" | "extcodecopy"
  | "returndataSize" | "returndataCopy"
  | "revertReturndata" | "returnReturndata" | "rawRevert" | "returndataOptionalBoolAt"
  | "blobbasefee" => true
  | _ => false

private def collectDeniedLowLevelMechanicsFromMechanics (mechanics : List String) : List String :=
  dedupPreserve (mechanics.filter isDeniedLowLevelMechanic)

/-- Collect unique low-level call and returndata mechanics used by a spec. -/
def collectLowLevelMechanics (spec : CompilationModel) : List String :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  dedupPreserve (collectLowLevelMechanicsFromStmts allStmts ++
    collectLowLevelMechanicsFromEcmModules (collectUsedEcmModulesFromStmts allStmts))

/-- Collect partially modeled linear-memory mechanics used by a spec. -/
def collectLinearMemoryMechanics (spec : CompilationModel) : List String :=
  collectLinearMemoryMechanicsFromMechanics (collectLowLevelMechanics spec)

/-- Collect not-modeled proxy / upgradeability mechanics used by a spec. -/
def collectProxyUpgradeabilityMechanics (spec : CompilationModel) : List String :=
  collectProxyUpgradeabilityMechanicsFromMechanics (collectLowLevelMechanics spec)

private partial def collectRuntimeIntrospectionExprMechanics : Expr → List String
  | .contractAddress => ["contractAddress"]
  | .txOrigin => ["txOrigin"]
  | .chainid => ["chainid"]
  | .selfBalance => ["selfBalance"]
  | .blockNumber => ["blockNumber"]
  | .blobbasefee => ["blobbasefee"]
  | .baseFee => ["baseFee"]
  | .gasPrice => ["gasPrice"]
  | .externalCall _ args
  | .internalCall _ args =>
      args.flatMap collectRuntimeIntrospectionExprMechanics
  | .call gas target value inOffset inSize outOffset outSize =>
      collectRuntimeIntrospectionExprMechanics gas ++ collectRuntimeIntrospectionExprMechanics target ++
        collectRuntimeIntrospectionExprMechanics value ++ collectRuntimeIntrospectionExprMechanics inOffset ++
        collectRuntimeIntrospectionExprMechanics inSize ++ collectRuntimeIntrospectionExprMechanics outOffset ++
        collectRuntimeIntrospectionExprMechanics outSize
  | .staticcall gas target inOffset inSize outOffset outSize
  | .delegatecall gas target inOffset inSize outOffset outSize =>
      collectRuntimeIntrospectionExprMechanics gas ++ collectRuntimeIntrospectionExprMechanics target ++
        collectRuntimeIntrospectionExprMechanics inOffset ++ collectRuntimeIntrospectionExprMechanics inSize ++
        collectRuntimeIntrospectionExprMechanics outOffset ++ collectRuntimeIntrospectionExprMechanics outSize
  | .returndataOptionalBoolAt outOffset
  | .mload outOffset
  | .tload outOffset
  | .calldataload outOffset
  | .extcodesize outOffset =>
      collectRuntimeIntrospectionExprMechanics outOffset
  | .keccak256 offset size =>
      collectRuntimeIntrospectionExprMechanics offset ++ collectRuntimeIntrospectionExprMechanics size
  | .mapping _ key
  | .mappingWord _ key _
  | .mappingPackedWord _ key _ _
  | .structMember _ key _ =>
      collectRuntimeIntrospectionExprMechanics key
  | .mapping2 _ key1 key2
  | .mapping2Word _ key1 key2 _
  | .structMember2 _ key1 key2 _ =>
      collectRuntimeIntrospectionExprMechanics key1 ++ collectRuntimeIntrospectionExprMechanics key2
  | .mappingChain _ keys =>
      keys.flatMap collectRuntimeIntrospectionExprMechanics
  | .mappingUint _ key
  | .arrayElement _ key
  | .memoryArrayElement _ key
  | .arrayElementWord _ key _ _
  | .arrayElementDynamicWord _ key _
  | .arrayElementDynamicMemberLength _ key _ =>
      collectRuntimeIntrospectionExprMechanics key
  | .arrayElementDynamicMemberElement _ key _ innerKey =>
      collectRuntimeIntrospectionExprMechanics key ++ collectRuntimeIntrospectionExprMechanics innerKey
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .gt a b | .sgt a b | .lt a b | .slt a b | .ge a b | .le a b
  | .logicalAnd a b | .logicalOr a b
  | .wMulDown a b | .wDivUp a b | .min a b | .max a b | .ceilDiv a b =>
      collectRuntimeIntrospectionExprMechanics a ++ collectRuntimeIntrospectionExprMechanics b
  | .mulDivDown a b c | .mulDivUp a b c
  | .mulDiv512Down a b c | .mulDiv512Up a b c =>
      collectRuntimeIntrospectionExprMechanics a ++ collectRuntimeIntrospectionExprMechanics b ++
        collectRuntimeIntrospectionExprMechanics c
  | .bitNot a | .logicalNot a =>
      collectRuntimeIntrospectionExprMechanics a
  | .ite cond thenVal elseVal =>
      collectRuntimeIntrospectionExprMechanics cond ++ collectRuntimeIntrospectionExprMechanics thenVal ++
        collectRuntimeIntrospectionExprMechanics elseVal
  | _ =>
      []

private def collectRuntimeIntrospectionMechanicsFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve <|
    Stmt.foldList
      (fun acc stmt md =>
        let direct :=
          match stmt with
          | .unsafeYul fragment =>
              fragment.mechanics.filterMap (fun mechanic =>
                if mechanic == .contractAddress || mechanic == .chainid ||
                    mechanic == .selfBalance || mechanic == .blockNumber ||
                    mechanic == .blobbasefee || mechanic == .baseFee ||
                    mechanic == .gasPrice then
                  some mechanic.toReportString
                else
                  none)
          | _ => []
        acc ++ direct ++ md.subexpressions.flatMap collectRuntimeIntrospectionExprMechanics)
      []
      stmts

/-- Collect partially modeled runtime-introspection mechanics used by a spec. -/
def collectRuntimeIntrospectionMechanics (spec : CompilationModel) : List String :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectRuntimeIntrospectionMechanicsFromStmts allStmts

/-- Collect unique axiomatized primitives used directly by a spec. -/
def collectAxiomatizedPrimitives (spec : CompilationModel) : List String :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectAxiomatizedPrimitivesFromStmts allStmts

private def collectAxiomatizedPrimitivesByStatus
    (spec : CompilationModel)
    (status : Compiler.ProofStatus) : List String :=
  match status with
  | .proved => []
  | .assumed => collectAxiomatizedPrimitives spec
  | .unchecked => []

private partial def collectExternalExprNames : Expr → List String
  | .externalCall name args =>
      if name == builtinExpName then
        args.flatMap collectExternalExprNames
      else
        name :: args.flatMap collectExternalExprNames
  | .call gas target value inOffset inSize outOffset outSize =>
      collectExternalExprNames gas ++ collectExternalExprNames target ++ collectExternalExprNames value ++
        collectExternalExprNames inOffset ++ collectExternalExprNames inSize ++
        collectExternalExprNames outOffset ++ collectExternalExprNames outSize
  | .staticcall gas target inOffset inSize outOffset outSize
  | .delegatecall gas target inOffset inSize outOffset outSize =>
      collectExternalExprNames gas ++ collectExternalExprNames target ++ collectExternalExprNames inOffset ++
        collectExternalExprNames inSize ++ collectExternalExprNames outOffset ++ collectExternalExprNames outSize
  | .returndataOptionalBoolAt outOffset
  | .mload outOffset
  | .tload outOffset
  | .calldataload outOffset
  | .extcodesize outOffset =>
      collectExternalExprNames outOffset
  | .keccak256 offset size =>
      collectExternalExprNames offset ++ collectExternalExprNames size
  | .mapping _ key
  | .mappingWord _ key _
  | .mappingPackedWord _ key _ _
  | .structMember _ key _ =>
      collectExternalExprNames key
  | .mapping2 _ key1 key2
  | .mapping2Word _ key1 key2 _
  | .structMember2 _ key1 key2 _ =>
      collectExternalExprNames key1 ++ collectExternalExprNames key2
  | .mappingChain _ keys =>
      keys.flatMap collectExternalExprNames
  | .mappingUint _ key
  | .arrayElement _ key
  | .memoryArrayElement _ key
  | .arrayElementWord _ key _ _
  | .arrayElementDynamicWord _ key _
  | .arrayElementDynamicMemberLength _ key _ =>
      collectExternalExprNames key
  | .arrayElementDynamicMemberElement _ key _ innerKey =>
      collectExternalExprNames key ++ collectExternalExprNames innerKey
  | .internalCall _ args =>
      args.flatMap collectExternalExprNames
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .gt a b | .sgt a b | .lt a b | .slt a b | .ge a b | .le a b
  | .logicalAnd a b | .logicalOr a b
  | .wMulDown a b | .wDivUp a b | .min a b | .max a b | .ceilDiv a b =>
      collectExternalExprNames a ++ collectExternalExprNames b
  | .mulDivDown a b c | .mulDivUp a b c
  | .mulDiv512Down a b c | .mulDiv512Up a b c =>
      collectExternalExprNames a ++ collectExternalExprNames b ++ collectExternalExprNames c
  | .bitNot a | .logicalNot a =>
      collectExternalExprNames a
  | .ite cond thenVal elseVal =>
      collectExternalExprNames cond ++ collectExternalExprNames thenVal ++ collectExternalExprNames elseVal
  | _ =>
      []

private def arrayElementWordLowLevelIndexSmoke : Expr :=
  Expr.arrayElementWord "cuts"
    (Expr.call (Expr.literal 5000) (Expr.literal 1) (Expr.literal 0)
      (Expr.literal 0) (Expr.literal 0) (Expr.literal 0) (Expr.literal 32))
    3 1

private def arrayElementWordAxiomatizedIndexSmoke : Expr :=
  Expr.arrayElementWord "cuts" (Expr.keccak256 (Expr.literal 0) (Expr.literal 64)) 3 1

private def arrayElementWordRuntimeIndexSmoke : Expr :=
  Expr.arrayElementWord "cuts" Expr.blockNumber 3 1

private def arrayElementWordExternalIndexSmoke : Expr :=
  Expr.arrayElementWord "cuts" (Expr.externalCall "oracle" []) 3 1

#guard (collectLowLevelExprMechanics arrayElementWordLowLevelIndexSmoke = ["call"])

#guard (collectAxiomatizedExprPrimitives arrayElementWordAxiomatizedIndexSmoke = ["keccak256"])

#guard (collectRuntimeIntrospectionExprMechanics arrayElementWordRuntimeIndexSmoke =
  ["blockNumber"])

#guard (collectExternalExprNames arrayElementWordExternalIndexSmoke = ["oracle"])

private def stmtAxiomatizedArgSmoke : Stmt :=
  Stmt.mstore (Expr.keccak256 (Expr.literal 0) (Expr.literal 64)) (Expr.literal 32)

private def stmtRuntimeArgSmoke : Stmt :=
  Stmt.mstore Expr.blockNumber (Expr.literal 32)

private def stmtExternalArgSmoke : Stmt :=
  Stmt.mstore (Expr.externalCall "oracle" []) (Expr.literal 32)

#guard (collectAxiomatizedPrimitivesFromStmts [stmtAxiomatizedArgSmoke] = ["keccak256"])

#guard (collectRuntimeIntrospectionMechanicsFromStmts [stmtRuntimeArgSmoke] = ["blockNumber"])

private def collectUsedExternalNamesFromStmts (stmts : List Stmt) : List String :=
  dedupPreserve <|
    Stmt.foldList
      (fun acc stmt md =>
        let direct :=
          match stmt with
          | .externalCallBind _ externalName _ => [externalName]
          | .tryExternalCallBind _ _ externalName _ => [externalName]
          | _ => []
        acc ++ direct ++ md.subexpressions.flatMap collectExternalExprNames)
      []
      stmts

private def collectUsedExternalAssumptionsFromStmts
    (externals : List ExternalFunction)
    (stmts : List Stmt) : List ExternalFunction :=
  let usedNames := collectUsedExternalNamesFromStmts stmts
  dedupExternalFunctions (externals.filter (fun ext => usedNames.contains ext.name))

private def collectUsedExternalNames (spec : CompilationModel) : List String :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectUsedExternalNamesFromStmts allStmts

/-- Collect linked external declarations that are actually referenced by the spec. -/
def collectUsedExternalAssumptions (spec : CompilationModel) : List ExternalFunction :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectUsedExternalAssumptionsFromStmts spec.externals allStmts

private def collectUsedExternalNamesByStatus
    (spec : CompilationModel)
    (status : Compiler.ProofStatus) : List String :=
  (collectUsedExternalAssumptions spec).foldl
    (fun (acc : List String) ext => if ext.proofStatus == status then acc ++ [ext.name] else acc)
    []

#guard (collectUsedExternalNamesFromStmts [stmtExternalArgSmoke] = ["oracle"])

/-- Collect ECM modules that are actually referenced by the spec, including
    constructor bodies. This shared view keeps machine-readable reports and
    compiler summaries aligned. -/
def collectUsedEcmModules (spec : CompilationModel) : List ECM.ExternalCallModule :=
  let stmtsFromFn (fn : FunctionSpec) := fn.body
  let stmtsFromCtor : List Stmt := match spec.constructor with
    | some ctor => ctor.body
    | none => []
  let allStmts := stmtsFromCtor ++ spec.functions.flatMap stmtsFromFn
  collectUsedEcmModulesFromStmts allStmts

private def collectUsedEcmModuleNamesByStatus
    (spec : CompilationModel)
    (status : Compiler.ProofStatus) : List String :=
  (collectUsedEcmModules spec).foldl
    (fun (acc : List String) mod => if mod.proofStatus == status then acc ++ [mod.name] else acc)
    []

private def collectLocalObligationsFromStmts
    (obligations : List LocalObligation)
    (stmts : List Stmt) : List LocalObligation :=
  dedupLocalObligations
    (obligations ++ Stmt.foldList
      (fun acc _ md =>
        acc ++ md.localObligations ++ collectTemplateIntrinsicObligationsFromMetadata md)
      [] stmts)

private def collectConstructorLocalObligations (spec : CompilationModel) : List LocalObligation :=
  match spec.constructor with
  | some ctor => ctor.localObligations
  | none => []

/-- Collect local proof obligations attached to functions/constructors. -/
def collectLocalObligations (spec : CompilationModel) : List LocalObligation :=
  let ctorObligations :=
    match spec.constructor with
    | some ctor => collectLocalObligationsFromStmts ctor.localObligations ctor.body
    | none => []
  let functionObligations :=
    spec.functions.flatMap fun fn => collectLocalObligationsFromStmts fn.localObligations fn.body
  dedupLocalObligations (ctorObligations ++ functionObligations)

private def collectUnsafeYulContractsFromStmts (stmts : List Stmt) : List UnsafeYulContract :=
  Stmt.foldList (fun acc _ md => acc ++ md.unsafeYulContracts) [] stmts

private def collectLocalObligationNamesByStatus
    (spec : CompilationModel)
    (status : Compiler.ProofStatus) : List String :=
  (collectLocalObligations spec).foldl
    (fun (acc : List String) obligation =>
      if obligation.proofStatus == status then acc ++ [obligation.name] else acc)
    []

private def proofStatusString (status : Compiler.ProofStatus) : String :=
  jsonString status.toJsonString

private def stringContainsSubstring (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def boundaryClassFromAxiom (assumption : String) : String :=
  if assumption.startsWith "erc20_" || assumption.startsWith "erc4626_" then
    "tokenModel"
  else if assumption.startsWith "oracle_" then
    "oracleSummary"
  else if assumption.startsWith "callback_" then
    "callback"
  else if assumption.startsWith "evm_" then
    "compilerIntrinsic"
  else if stringContainsSubstring assumption "storage" || stringContainsSubstring assumption "layout" then
    "storageLayoutAssumption"
  else if stringContainsSubstring assumption "abi" ||
      stringContainsSubstring assumption "call" ||
      stringContainsSubstring assumption "interface" then
    "abiBoundary"
  else
    "externalCall"

private def boundaryClassFromAxioms (axioms : List String) : String :=
  match axioms with
  | [] => "externalCall"
  | assumption :: _ => boundaryClassFromAxiom assumption

private def boundaryClassFromModule (mod : ECM.ExternalCallModule) : String :=
  match mod.name with
  | "ecrecover" | "sha256Memory" | "sha256" | "bn256Add" | "bn256ScalarMul" | "bn256Pairing"
  | "revertMemoryBytes" =>
      "compilerIntrinsic"
  | "oracleReadUint256" | "oracleSummary" =>
      "oracleSummary"
  | "callback" =>
      "callback"
  | "safeTransfer" | "safeTransferFrom" | "safeApprove"
  | "solmateSafeTransfer" | "solmateSafeTransferFrom"
  | "legacyStringSafeTransfer" | "legacyStringSafeTransferFrom"
  | "balanceOf" | "allowance" | "totalSupply"
  | "previewDeposit" | "previewMint" | "previewWithdraw" | "previewRedeem"
  | "convertToAssets" | "convertToShares" | "totalAssets" | "asset"
  | "maxDeposit" | "maxMint" | "maxWithdraw" | "maxRedeem" | "deposit" =>
      "tokenModel"
  | "externalCallWithReturn" | "externalCallWithReturns" | "externalCallNoReturn" | "externalCallAbi"
  | "callWithValue" | "callWithValueBytes"
  | "bubblingValueCall" | "bubblingValueCallNoOutput" | "selfDelegateMulticallBytes" =>
      "abiBoundary"
  | "create2Deploy" | "sstore2ReadCode" =>
      "storageLayoutAssumption"
  | _ =>
      boundaryClassFromAxioms mod.axioms

private def boundaryClassFromExternal (entry : ExternalFunction) : String :=
  if entry.axiomNames.any (fun assumption => assumption.startsWith "oracle_") then
    "oracleSummary"
  else if entry.axiomNames.any (fun assumption =>
      assumption.startsWith "erc20_" || assumption.startsWith "erc4626_") then
    "tokenModel"
  else
    match entry.linkMode with
    | .external => "externalCall"
    | .objectLinked | .inline | .compilerRuntime => "compilerIntrinsic"

private def assumptionJson (entry : ExternalFunction) : String :=
  jsonObject [
    ("name", jsonString entry.name),
    ("status", proofStatusString entry.proofStatus),
    ("linkMode", jsonString entry.linkMode.toJsonString),
    ("axioms", jsonArray (entry.axiomNames.map jsonString)),
    ("boundaryClass", jsonString (boundaryClassFromExternal entry))
  ]

/-- Stable machine-readable assumption name for a trusted primitive boundary. -/
def primitiveAssumptionName (primitive : String) : String :=
  match primitive with
  | "keccak256" => "keccak256_memory_slice_matches_evm"
  | other => s!"{other}_assumed"

private def primitiveAssumptionJson (primitive : String) : String :=
  jsonObject [
    ("primitive", jsonString primitive),
    ("status", proofStatusString .assumed),
    ("assumption", jsonString (primitiveAssumptionName primitive)),
    ("boundaryClass", jsonString "compilerIntrinsic")
  ]

private def ecmJson (entry : String × String) : String :=
  jsonObject [
    ("module", jsonString entry.1),
    ("assumption", jsonString entry.2),
    ("boundaryClass", jsonString (boundaryClassFromAxiom entry.2))
  ]

private def externalSummaryJson (summary : ECM.StatefulExternal.Summary) : String :=
  jsonObject [
    ("name", jsonString summary.name),
    ("selector",
      match summary.selector with
      | some selector => toString selector
      | none => "null"),
    ("mutability", jsonString summary.mutability.toJsonString),
    ("assumptions", jsonArray (summary.assumptionNames.map jsonString))
  ]

private def ecmModuleJson (entry : ECM.ExternalCallModule) : String :=
  jsonObject [
    ("module", jsonString entry.name),
    ("status", proofStatusString entry.proofStatus),
    ("axioms", jsonArray (entry.axioms.map jsonString)),
    ("boundaryClass", jsonString (boundaryClassFromModule entry)),
    ("externalSummary", externalSummaryJson entry.externalSummary)
  ]

private def frameSpecJson (frame : FrameSpec) : String :=
  jsonObject [
    ("localReads", jsonArray (frame.localReads.map jsonString)),
    ("localWrites", jsonArray (frame.localWrites.map jsonString)),
    ("memoryReads", jsonArray (frame.memoryReads.map jsonString)),
    ("memoryWrites", jsonArray (frame.memoryWrites.map jsonString)),
    ("storageReads", jsonArray (frame.storageReads.map jsonString)),
    ("storageWrites", jsonArray (frame.storageWrites.map jsonString)),
    ("transientReads", jsonArray (frame.transientReads.map jsonString)),
    ("transientWrites", jsonArray (frame.transientWrites.map jsonString))
  ]

private def unsafeYulContractJson (contract : UnsafeYulContract) : String :=
  jsonObject [
    ("name", jsonString contract.name),
    ("summary", jsonString contract.summary),
    ("frame", frameSpecJson contract.frame)
  ]

private def localObligationJson (entry : LocalObligation) : String :=
  jsonObject [
    ("name", jsonString entry.name),
    ("status", proofStatusString entry.proofStatus),
    ("obligation", jsonString entry.obligation)
  ]

private structure AssumptionReportEntry where
  category : String
  boundaryClass : String
  siteKind : String
  siteName : String
  name : String
  status : ProofStatus
  detail : String := ""
  assumption : String := ""
  linkMode : String := ""
  moduleName : String := ""
  axioms : List String := []
  mutability : String := ""
  selector : Option Nat := none

private def assumptionReportEntryJson (entry : AssumptionReportEntry) : String :=
  jsonObject [
    ("category", jsonString entry.category),
    ("siteKind", jsonString entry.siteKind),
    ("siteName", jsonString entry.siteName),
    ("name", jsonString entry.name),
    ("status", proofStatusString entry.status),
    ("detail", jsonString entry.detail),
    ("assumption", jsonString entry.assumption),
    ("linkMode", jsonString entry.linkMode),
    ("module", jsonString entry.moduleName),
    ("axioms", jsonArray (entry.axioms.map jsonString)),
    ("mutability", jsonString entry.mutability),
    ("selector",
      match entry.selector with
      | some selector => toString selector
      | none => "null"),
    ("boundaryClass", jsonString entry.boundaryClass)
  ]

private def proofStatusBucketJson
    (primitives externals modules localObligations : List String) : String :=
  jsonObject [
    ("axiomatizedPrimitives", jsonArray (primitives.map jsonString)),
    ("linkedExternals", jsonArray (externals.map jsonString)),
    ("ecmModules", jsonArray (modules.map jsonString)),
    ("localObligations", jsonArray (localObligations.map jsonString))
  ]

private def proofStatusJson (spec : CompilationModel) : String :=
  jsonObject [
    ("proved", proofStatusBucketJson
      (collectAxiomatizedPrimitivesByStatus spec .proved)
      (collectUsedExternalNamesByStatus spec .proved)
      (collectUsedEcmModuleNamesByStatus spec .proved)
      (collectLocalObligationNamesByStatus spec .proved)),
    ("assumed", proofStatusBucketJson
      (collectAxiomatizedPrimitivesByStatus spec .assumed)
      (collectUsedExternalNamesByStatus spec .assumed)
      (collectUsedEcmModuleNamesByStatus spec .assumed)
      (collectLocalObligationNamesByStatus spec .assumed)),
    ("unchecked", proofStatusBucketJson
      (collectAxiomatizedPrimitivesByStatus spec .unchecked)
      (collectUsedExternalNamesByStatus spec .unchecked)
      (collectUsedEcmModuleNamesByStatus spec .unchecked)
      (collectLocalObligationNamesByStatus spec .unchecked))
  ]

private def proofStatusBucketJsonForSite
    (primitives : List String)
    (externals : List ExternalFunction)
    (modules : List ECM.ExternalCallModule)
    (localObligations : List LocalObligation)
    (status : Compiler.ProofStatus) : String :=
  let primitiveBucket :=
    if status == .assumed then primitives.map jsonString else []
  let externalBucket :=
    (externals.filter (fun ext => ext.proofStatus == status)).map (fun ext => jsonString ext.name)
  let moduleBucket :=
    (modules.filter (fun mod => mod.proofStatus == status)).map (fun mod => jsonString mod.name)
  let localObligationBucket :=
    (localObligations.filter (fun obligation => obligation.proofStatus == status)).map
      (fun obligation => jsonString obligation.name)
  proofStatusBucketJson primitiveBucket externalBucket moduleBucket localObligationBucket

private def proofStatusJsonForSite
    (primitives : List String)
    (externals : List ExternalFunction)
    (modules : List ECM.ExternalCallModule)
    (localObligations : List LocalObligation) : String :=
  jsonObject [
    ("proved", proofStatusBucketJsonForSite primitives externals modules localObligations .proved),
    ("assumed", proofStatusBucketJsonForSite primitives externals modules localObligations .assumed),
    ("unchecked", proofStatusBucketJsonForSite primitives externals modules localObligations .unchecked)
  ]

private def hasUncheckedDependenciesForSite
    (externals : List ExternalFunction)
    (modules : List ECM.ExternalCallModule) : Bool :=
  externals.any (fun ext => ext.proofStatus == .unchecked) ||
    modules.any (fun mod => mod.proofStatus == .unchecked)

private def hasDependenciesForStatusesForSite
    (statuses : List Compiler.ProofStatus)
    (externals : List ExternalFunction)
    (modules : List ECM.ExternalCallModule) : Bool :=
  externals.any (fun ext => statuses.contains ext.proofStatus) ||
    modules.any (fun mod => statuses.contains mod.proofStatus)

private structure UsageSiteSummary where
  kind : String
  name : String
  mechanics : List String
  eventEmission : List String
  proxyUpgradeability : List String
  runtimeIntrospection : List String
  primitives : List String
  externals : List ExternalFunction
  modules : List ECM.ExternalCallModule
  localObligations : List LocalObligation
  unsafeYulContracts : List UnsafeYulContract
  unsafeBlocks : List String

/-- Canonical `LocalObligation` recording that a theorem assumes `CallbackBounded`
for the contract's `entrypointRegistry` (#2564). -/
def LocalObligation.callbackBounded (contractName : String := "") : LocalObligation :=
  { name := "CallbackBounded"
    proofStatus := .assumed
    obligation :=
      if contractName.isEmpty then
        "Adversary callbacks restricted to entrypointRegistry (CallbackBounded)"
      else
        s!"Adversary callbacks restricted to {contractName}.entrypointRegistry (CallbackBounded)" }

/-- Canonical `LocalObligation` recording that a theorem assumes the packaged
`Verity.EVMHyp` environment hypotheses (#2564). -/
def LocalObligation.evmHyp : LocalObligation :=
  { name := "EVMHyp"
    proofStatus := .assumed
    obligation := "EVM facts assumed: s.sender ≠ 0, s.thisAddress ≠ 0, s.chainId ≠ 0" }

/-- Canonical `LocalObligation` recording that a theorem assumes `s.sender ≠ 0`
(`msgSender_ne_zero`, #2564). -/
def LocalObligation.msgSenderNeZero : LocalObligation :=
  { name := "msgSender_ne_zero"
    proofStatus := .assumed
    obligation := "EVM facts assumed: s.sender ≠ 0" }

/-- Canonical `LocalObligation` recording that a theorem assumes
`s.thisAddress ≠ 0` (`thisAddress_ne_zero`, #2564). -/
def LocalObligation.thisAddressNeZero : LocalObligation :=
  { name := "thisAddress_ne_zero"
    proofStatus := .assumed
    obligation := "EVM facts assumed: s.thisAddress ≠ 0" }

/-- Canonical `LocalObligation` recording that a theorem assumes `s.chainId ≠ 0`
(`chainId_ne_zero`, #2564). -/
def LocalObligation.chainIdNeZero : LocalObligation :=
  { name := "chainId_ne_zero"
    proofStatus := .assumed
    obligation := "EVM facts assumed: s.chainId ≠ 0" }

private def constNameMatchesSuffix (constName suffix : String) : Bool :=
  constName == suffix || constName.endsWith s!".{suffix}"

/-- Extract `CallbackBounded` and `EVMHyp` / `msgSender_ne_zero` theorem
assumptions from the list of constant names referenced by a theorem (#2564). -/
def theoremAssumptionsFromUsedConstants
    (constNames : List String) (contractName : String := "") : List LocalObligation :=
  let cb :=
    if constNames.any (fun c => constNameMatchesSuffix c "CallbackBounded") then
      [LocalObligation.callbackBounded contractName]
    else []
  let evm :=
    if constNames.any (fun c => constNameMatchesSuffix c "EVMHyp") then
      [LocalObligation.evmHyp]
    else []
  let msgSender :=
    if constNames.any (fun c => constNameMatchesSuffix c "msgSender_ne_zero") then
      [LocalObligation.msgSenderNeZero]
    else []
  let thisAddr :=
    if constNames.any (fun c => constNameMatchesSuffix c "thisAddress_ne_zero") then
      [LocalObligation.thisAddressNeZero]
    else []
  let chainId :=
    if constNames.any (fun c => constNameMatchesSuffix c "chainId_ne_zero") then
      [LocalObligation.chainIdNeZero]
    else []
  dedupLocalObligations (cb ++ evm ++ msgSender ++ thisAddr ++ chainId)

/-- Extract `CallbackBounded` and `EVMHyp` / `msgSender_ne_zero` theorem
assumptions directly from a Lean `Expr` (such as a theorem's type, #2564). -/
def theoremAssumptionsFromExpr
    (e : Lean.Expr) (contractName : String := "") : List LocalObligation :=
  theoremAssumptionsFromUsedConstants
    (e.getUsedConstants.toList.map toString) contractName

/-- Inspect a theorem in `env` and return the `CallbackBounded` / `EVMHyp`
assumptions referenced in its type or proof term (#2564). -/
def collectTheoremAssumptions
    (env : Lean.Environment) (thmName : Lean.Name) (contractName : String := "") :
    List LocalObligation :=
  match env.find? thmName with
  | none => []
  | some info =>
      let typeConsts := info.type.getUsedConstants.toList.map toString
      let valConsts :=
        match info.value? with
        | some v => v.getUsedConstants.toList.map toString
        | none => []
      theoremAssumptionsFromUsedConstants (typeConsts ++ valConsts) contractName

/-- Attach theorem-level obligations (such as `CallbackBounded` or `EVMHyp`) to
a `FunctionSpec` so the trust and assumption reports surface them (#2564). -/
def FunctionSpec.withTheoremAssumptions
    (fn : FunctionSpec) (obligations : List LocalObligation) : FunctionSpec :=
  { fn with localObligations := dedupLocalObligations (fn.localObligations ++ obligations) }

/-- Attach theorem-level obligations (such as `CallbackBounded` or `EVMHyp`) to
function `fnName` (or to all external functions when `fnName` is empty) in
`spec` (#2564). -/
def CompilationModel.withTheoremAssumptions
    (spec : CompilationModel) (fnName : String) (obligations : List LocalObligation) :
    CompilationModel :=
  { spec with
    functions := spec.functions.map fun fn =>
      if (fnName.isEmpty && !fn.isInternal) || fn.name == fnName then
        fn.withTheoremAssumptions obligations
      else
        fn }

/-- Attach theorem-level obligations extracted from the constant names used by a
theorem to function `fnName` in `spec` (#2564). -/
def CompilationModel.withTheoremConstantAssumptions
    (spec : CompilationModel) (fnName : String) (constNames : List String) :
    CompilationModel :=
  spec.withTheoremAssumptions fnName
    (theoremAssumptionsFromUsedConstants constNames spec.name)

private def isCallbackBoundedObligationName (name : String) : Bool :=
  name == "CallbackBounded" ||
    name.startsWith "CallbackBounded." ||
    name.startsWith "callback_bounded"

private def isEvmHypObligationName (name : String) : Bool :=
  name == "EVMHyp" ||
    name.startsWith "EVMHyp." ||
    name.startsWith "evm_hyp" ||
    name == "msgSender_ne_zero" ||
    name == "thisAddress_ne_zero" ||
    name == "chainId_ne_zero"

private def boundaryClassFromLocalObligation (obligation : LocalObligation) : String :=
  if isCallbackBoundedObligationName obligation.name then
    "callback"
  else if isEvmHypObligationName obligation.name then
    "compilerIntrinsic"
  else
    "gate"

private def assumptionFromLocalObligation (obligation : LocalObligation) : String :=
  if isCallbackBoundedObligationName obligation.name then
    "CallbackBounded"
  else if isEvmHypObligationName obligation.name then
    "EVM facts assumed"
  else
    ""

private def ecmAxiomsFromModules (modules : List ECM.ExternalCallModule) : List (String × String) :=
  modules.flatMap (fun mod => mod.axioms.map (fun assumption => (mod.name, assumption)))

private def boundaryClassesForSite (site : UsageSiteSummary) : List String :=
  dedupPreserve <|
    (site.primitives.map (fun _ => "compilerIntrinsic")) ++
    (site.externals.map boundaryClassFromExternal) ++
    (site.modules.map boundaryClassFromModule) ++
    (site.localObligations.map boundaryClassFromLocalObligation) ++
    (site.eventEmission.map (fun _ => "event")) ++
    (site.proxyUpgradeability.map (fun _ => "externalCall")) ++
    (site.runtimeIntrospection.map (fun _ => "compilerIntrinsic")) ++
    ((collectLinearMemoryMechanicsFromMechanics site.mechanics).map (fun _ => "abiBoundary"))

private def siteHasTrustSurface
    (externals : List ExternalFunction)
    (localObligations : List LocalObligation)
    (stmts : List Stmt) : Bool :=
  !(collectLowLevelMechanicsFromStmts stmts).isEmpty ||
    !(collectEventEmissionMechanicsFromStmts stmts).isEmpty ||
    !(collectProxyUpgradeabilityMechanicsFromMechanics (collectLowLevelMechanicsFromStmts stmts)).isEmpty ||
    !(collectRuntimeIntrospectionMechanicsFromStmts stmts).isEmpty ||
    !(collectAxiomatizedPrimitivesFromStmts stmts).isEmpty ||
    !(collectUsedExternalAssumptionsFromStmts externals stmts).isEmpty ||
    !(collectUsedEcmModulesFromStmts stmts).isEmpty ||
    !(collectLocalObligationsFromStmts localObligations stmts).isEmpty ||
    !(collectUnsafeYulContractsFromStmts stmts).isEmpty ||
    !(collectUnsafeBlockReasonsFromStmts stmts).isEmpty

private def usageSiteSummary
    (spec : CompilationModel)
    (kind name : String)
    (localObligations : List LocalObligation)
    (stmts : List Stmt) :
    UsageSiteSummary :=
  let siteModules := collectUsedEcmModulesFromStmts stmts
  let mechanics :=
    dedupPreserve (collectLowLevelMechanicsFromStmts stmts ++
      collectLowLevelMechanicsFromEcmModules siteModules)
  let eventEmission := collectEventEmissionMechanicsFromStmts stmts
  let proxyUpgradeability := collectProxyUpgradeabilityMechanicsFromMechanics mechanics
  let runtimeIntrospection := collectRuntimeIntrospectionMechanicsFromStmts stmts
  let primitives := collectAxiomatizedPrimitivesFromStmts stmts
  let siteExternals := collectUsedExternalAssumptionsFromStmts spec.externals stmts
  let siteLocalObligations := collectLocalObligationsFromStmts localObligations stmts
  let siteUnsafeYulContracts := collectUnsafeYulContractsFromStmts stmts
  let siteUnsafeBlocks := collectUnsafeBlockReasonsFromStmts stmts
  { kind := kind
    name := name
    mechanics := mechanics
    eventEmission := eventEmission
    proxyUpgradeability := proxyUpgradeability
    runtimeIntrospection := runtimeIntrospection
    primitives := primitives
    externals := siteExternals
    modules := siteModules
    localObligations := siteLocalObligations
    unsafeYulContracts := siteUnsafeYulContracts
    unsafeBlocks := siteUnsafeBlocks }

private def collectUsageSiteSummaries (spec : CompilationModel) : List UsageSiteSummary :=
  let constructorSites :=
    match spec.constructor with
    | some ctor =>
        if siteHasTrustSurface spec.externals ctor.localObligations ctor.body then
          [usageSiteSummary spec "constructor" "constructor" ctor.localObligations ctor.body]
        else
          []
    | none => []
  let functionSites :=
    spec.functions.foldl
      (fun (acc : List UsageSiteSummary) fn =>
        if siteHasTrustSurface spec.externals fn.localObligations fn.body then
          acc ++ [usageSiteSummary spec "function" fn.name fn.localObligations fn.body]
        else
          acc)
      []
  constructorSites ++ functionSites

private def boundaryClassesForSpec (spec : CompilationModel) : List String :=
  dedupPreserve ((collectUsageSiteSummaries spec).flatMap boundaryClassesForSite)

private def usageSitesJson (spec : CompilationModel) : String :=
  let siteJson (site : UsageSiteSummary) : String :=
    let linearMemoryMechanics := collectLinearMemoryMechanicsFromMechanics site.mechanics
    jsonObject [
      ("kind", jsonString site.kind),
      ("name", jsonString site.name),
      ("boundaryClasses", jsonArray ((boundaryClassesForSite site).map jsonString)),
      ("modeledLowLevelMechanics", jsonArray (site.mechanics.map jsonString)),
      ("notModeledEventEmission", jsonArray (site.eventEmission.map jsonString)),
      ("notModeledProxyUpgradeability", jsonArray (site.proxyUpgradeability.map jsonString)),
      ("partiallyModeledLinearMemoryMechanics", jsonArray (linearMemoryMechanics.map jsonString)),
      ("partiallyModeledRuntimeIntrospection", jsonArray (site.runtimeIntrospection.map jsonString)),
      ("axiomatizedPrimitives", jsonArray (site.primitives.map jsonString)),
      ("proofStatus", proofStatusJsonForSite site.primitives site.externals site.modules site.localObligations),
      ("localObligations", jsonArray (site.localObligations.map localObligationJson)),
      ("unsafeYulContracts", jsonArray (site.unsafeYulContracts.map unsafeYulContractJson)),
      ("unsafeBlocks", jsonArray (site.unsafeBlocks.map jsonString)),
      ("hasUncheckedDependencies",
        if hasUncheckedDependenciesForSite site.externals site.modules then "true" else "false"),
      ("externalAssumptions", jsonObject [
        ("axiomatizedPrimitives", jsonArray (site.primitives.map primitiveAssumptionJson)),
        ("linkedExternals", jsonArray (site.externals.map assumptionJson)),
        ("ecmAxioms", jsonArray ((ecmAxiomsFromModules site.modules).map ecmJson)),
        ("ecmModules", jsonArray (site.modules.map ecmModuleJson)),
        ("externalSummaries", jsonArray (site.modules.map (fun mod =>
          externalSummaryJson mod.externalSummary)))
      ])
    ]
  jsonArray ((collectUsageSiteSummaries spec).map siteJson)

private def assumptionReportEntriesForSite (site : UsageSiteSummary) : List AssumptionReportEntry :=
  let primitiveEntries :=
    site.primitives.map (fun primitive =>
      { category := "axiomatizedPrimitive"
        boundaryClass := "compilerIntrinsic"
        siteKind := site.kind
        siteName := site.name
        name := primitive
        status := .assumed
        assumption := primitiveAssumptionName primitive })
  let externalEntries :=
    site.externals.map (fun ext =>
      { category := "linkedExternal"
        boundaryClass := boundaryClassFromExternal ext
        siteKind := site.kind
        siteName := site.name
        name := ext.name
        status := ext.proofStatus
        linkMode := ext.linkMode.toJsonString
        axioms := ext.axiomNames })
  let moduleEntries :=
    site.modules.map (fun mod =>
      { category := "ecmModule"
        boundaryClass := boundaryClassFromModule mod
        siteKind := site.kind
        siteName := site.name
        name := mod.name
        status := mod.proofStatus
        axioms := mod.axioms })
  let axiomEntries :=
    site.modules.flatMap (fun mod =>
      mod.axioms.map (fun assumptionName =>
        { category := "ecmAxiom"
          boundaryClass := boundaryClassFromAxiom assumptionName
          siteKind := site.kind
          siteName := site.name
          name := assumptionName
          status := mod.proofStatus
          moduleName := mod.name }))
  let summaryEntries :=
    site.modules.map (fun mod =>
      let summary := mod.externalSummary
      { category := "externalSummary"
        boundaryClass := boundaryClassFromModule mod
        siteKind := site.kind
        siteName := site.name
        name := summary.name
        status := mod.proofStatus
        moduleName := mod.name
        axioms := summary.assumptionNames
        mutability := summary.mutability.toJsonString
        selector := summary.selector })
  let localObligationEntries :=
    site.localObligations.map (fun obligation =>
      { category := "localObligation"
        boundaryClass := boundaryClassFromLocalObligation obligation
        siteKind := site.kind
        siteName := site.name
        name := obligation.name
        status := obligation.proofStatus
        detail := obligation.obligation
        assumption := assumptionFromLocalObligation obligation })
  primitiveEntries ++ externalEntries ++ moduleEntries ++ axiomEntries ++ summaryEntries ++
    localObligationEntries

private def assumptionReportEntries (spec : CompilationModel) : List AssumptionReportEntry :=
  (collectUsageSiteSummaries spec).flatMap assumptionReportEntriesForSite

private def undischargedAssumptionReportEntries (spec : CompilationModel) : List AssumptionReportEntry :=
  (assumptionReportEntries spec).filter (fun entry => entry.status != .proved)

private def namesByProofStatus
    (status : ProofStatus)
    (externals : List ExternalFunction)
    (modules : List ECM.ExternalCallModule) : (List String × List String) :=
  let externalNames := externals.foldl
    (fun (acc : List String) ext => if ext.proofStatus == status then acc ++ [ext.name] else acc)
    []
  let moduleNames := modules.foldl
    (fun (acc : List String) mod => if mod.proofStatus == status then acc ++ [mod.name] else acc)
    []
  (externalNames, moduleNames)

/-- Render localized trust-surface lines for verbose compiler output. -/
def emitVerboseUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            let (provedExternals, provedModules) :=
              namesByProofStatus .proved site.externals site.modules
            let (assumedExternals, assumedModules) :=
              namesByProofStatus .assumed site.externals site.modules
            let (uncheckedExternals, uncheckedModules) :=
              namesByProofStatus .unchecked site.externals site.modules
            let provedLocalObligations :=
              site.localObligations.foldl
                (fun (acc : List String) obligation =>
                  if obligation.proofStatus == ProofStatus.proved then acc ++ [obligation.name] else acc)
                []
            let assumedLocalObligations :=
              site.localObligations.foldl
                (fun (acc : List String) obligation =>
                  if obligation.proofStatus == ProofStatus.assumed then acc ++ [obligation.name] else acc)
                []
            let uncheckedLocalObligations :=
              site.localObligations.foldl
                (fun (acc : List String) obligation =>
                  if obligation.proofStatus == ProofStatus.unchecked then acc ++ [obligation.name] else acc)
                []
            let heading := s!"  {spec.name} [{site.kind}:{site.name}]"
            let mechanicsLines :=
              if site.mechanics.isEmpty then [] else
                [s!"    low-level mechanics: {String.intercalate ", " site.mechanics}"]
            let eventEmissionLines :=
              if site.eventEmission.isEmpty then [] else
                [s!"    not modeled event emission: {String.intercalate ", " site.eventEmission}"]
            let proxyUpgradeabilityLines :=
              if site.proxyUpgradeability.isEmpty then [] else
                [s!"    not modeled proxy / upgradeability: {String.intercalate ", " site.proxyUpgradeability}"]
            let linearMemoryMechanics := collectLinearMemoryMechanicsFromMechanics site.mechanics
            let linearMemoryLines :=
              if linearMemoryMechanics.isEmpty then [] else
                [s!"    partially modeled linear memory: {String.intercalate ", " linearMemoryMechanics}"]
            let runtimeIntrospectionLines :=
              if site.runtimeIntrospection.isEmpty then [] else
                [s!"    partially modeled runtime introspection: {String.intercalate ", " site.runtimeIntrospection}"]
            let primitiveLines :=
              if site.primitives.isEmpty then [] else
                [s!"    axiomatized primitives: {String.intercalate ", " site.primitives}"] ++
                site.primitives.map
                  (fun primitive =>
                    s!"    [primitive:{primitive}][assumed] {primitiveAssumptionName primitive}")
            let provedLocalObligationLines :=
              if provedLocalObligations.isEmpty then [] else
                [s!"    proved local obligations: {String.intercalate ", " provedLocalObligations}"]
            let assumedLocalObligationLines :=
              if assumedLocalObligations.isEmpty then [] else
                [s!"    assumed local obligations: {String.intercalate ", " assumedLocalObligations}"]
            let uncheckedLocalObligationLines :=
              if uncheckedLocalObligations.isEmpty then [] else
                [s!"    unchecked local obligations: {String.intercalate ", " uncheckedLocalObligations}"]
            let provedLines :=
              (if provedExternals.isEmpty then [] else
                [s!"    proved linked externals: {String.intercalate ", " provedExternals}"]) ++
              (if provedModules.isEmpty then [] else
                [s!"    proved ECM modules: {String.intercalate ", " provedModules}"])
            let assumedLines :=
              (if assumedExternals.isEmpty then [] else
                [s!"    assumed linked externals: {String.intercalate ", " assumedExternals}"]) ++
              (if assumedModules.isEmpty then [] else
                [s!"    assumed ECM modules: {String.intercalate ", " assumedModules}"])
            let uncheckedLines :=
              (if uncheckedExternals.isEmpty then [] else
                [s!"    unchecked linked externals: {String.intercalate ", " uncheckedExternals}"]) ++
              (if uncheckedModules.isEmpty then [] else
                [s!"    unchecked ECM modules: {String.intercalate ", " uncheckedModules}"])
            let externalAssumptionLines :=
              site.externals.foldl
                (fun extAcc ext =>
                  let renderedAxioms :=
                    if ext.axiomNames.isEmpty then "(no declared axioms)"
                    else String.intercalate ", " ext.axiomNames
                  extAcc ++
                    [s!"    [linked:{ext.name}][{ext.proofStatus.toJsonString}][{ext.linkMode.toJsonString}] {renderedAxioms}"])
                []
            let ecmAxiomLines :=
              site.modules.foldl
                (fun (modAcc : List String) mod =>
                  let assumptionLines :=
                    mod.axioms.map
                      (fun assumption =>
                        s!"    [ecm:{mod.name}][{mod.proofStatus.toJsonString}] {assumption}")
                  if assumptionLines.isEmpty then
                    modAcc ++ [s!"    [ecm:{mod.name}][{mod.proofStatus.toJsonString}] (no declared axioms)"]
                  else
                    modAcc ++ assumptionLines)
                []
            let unsafeBlockLines :=
              if site.unsafeBlocks.isEmpty then [] else
                [s!"    unsafe blocks: {site.unsafeBlocks.length}"] ++
                site.unsafeBlocks.map (fun reason => s!"    [unsafe] \"{reason}\"")
            let localObligationLines :=
              site.localObligations.map
                (fun obligation =>
                  s!"    [local:{obligation.name}][{obligation.proofStatus.toJsonString}] {obligation.obligation}")
            siteAcc ++
              [heading] ++
              mechanicsLines ++
              eventEmissionLines ++
              proxyUpgradeabilityLines ++
              linearMemoryLines ++
              runtimeIntrospectionLines ++
              primitiveLines ++
              provedLocalObligationLines ++
              provedLines ++
              assumedLocalObligationLines ++
              assumedLines ++
              uncheckedLocalObligationLines ++
              uncheckedLines ++
              externalAssumptionLines ++
              ecmAxiomLines ++
              unsafeBlockLines ++
              localObligationLines)
          []
      acc ++ siteLines)
    []

/-- Render localized unchecked-foreign-dependency lines for fail-closed diagnostics. -/
private def emitUsageSiteLinesForStatuses
    (specs : List CompilationModel)
    (statuses : List Compiler.ProofStatus) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            let dependencyCategories :=
              statuses.foldl
                (fun categoryAcc status =>
                  let (externals, modules) := namesByProofStatus status site.externals site.modules
                  categoryAcc ++
                    (if externals.isEmpty then [] else
                      [s!"{status.toJsonString} linked externals: {String.intercalate ", " externals}"]) ++
                    (if modules.isEmpty then [] else
                      [s!"{status.toJsonString} ECM modules: {String.intercalate ", " modules}"]))
                []
            if dependencyCategories.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate "; " dependencyCategories}"])
          []
      acc ++ siteLines)
    []

/-- Render localized unchecked-foreign-dependency lines for fail-closed diagnostics. -/
def emitUncheckedUsageSiteLines (specs : List CompilationModel) : List String :=
  emitUsageSiteLinesForStatuses specs [.unchecked]

/-- Render localized assumed-or-unchecked foreign-dependency lines for proof-strict diagnostics. -/
def emitAssumedUsageSiteLines (specs : List CompilationModel) : List String :=
  emitUsageSiteLinesForStatuses specs [.assumed, .unchecked]

/-- Render localized partially modeled linear-memory lines for proof-strict diagnostics. -/
def emitLinearMemoryUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            let linearMemoryMechanics := collectLinearMemoryMechanicsFromMechanics site.mechanics
            if linearMemoryMechanics.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate ", " linearMemoryMechanics}"])
          []
      acc ++ siteLines)
    []

/-- Render localized partially modeled runtime-introspection lines for proof-strict diagnostics. -/
def emitRuntimeIntrospectionUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            if site.runtimeIntrospection.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate ", " site.runtimeIntrospection}"])
          []
      acc ++ siteLines)
    []

/-- Render localized not-modeled event-emission lines for proof-strict diagnostics. -/
def emitEventEmissionUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            if site.eventEmission.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate ", " site.eventEmission}"])
          []
      acc ++ siteLines)
    []

/-- Render localized not-modeled proxy / upgradeability lines for proof-strict diagnostics. -/
def emitProxyUpgradeabilityUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            if site.proxyUpgradeability.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate ", " site.proxyUpgradeability}"])
          []
      acc ++ siteLines)
    []

/-- Render localized axiomatized-primitive lines for proof-strict diagnostics. -/
def emitAxiomatizedPrimitiveUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            if site.primitives.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate ", " site.primitives}"])
          []
      acc ++ siteLines)
    []

/-- Render localized undischarged local-obligation lines for proof-strict diagnostics. -/
def emitLocalObligationUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            let undischarged :=
              site.localObligations.filter (fun obligation => obligation.proofStatus != .proved)
            if undischarged.isEmpty then
              siteAcc
            else
              let rendered :=
                undischarged.map
                  (fun obligation =>
                    s!"{obligation.proofStatus.toJsonString} local obligations: {obligation.name}")
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate "; " rendered}"])
          []
      acc ++ siteLines)
    []

/-- Render localized low-level-mechanics lines for fail-closed diagnostics. -/
def emitLowLevelMechanicsUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            let lowLevelMechanics := collectDeniedLowLevelMechanicsFromMechanics site.mechanics
            if lowLevelMechanics.isEmpty then
              siteAcc
            else
              siteAcc ++
                [s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate ", " lowLevelMechanics}"])
          []
      acc ++ siteLines)
    []

/-- True when a contract depends on any foreign surface marked `unchecked`. -/
def hasUncheckedDependencies (spec : CompilationModel) : Bool :=
  !(collectUsedExternalNamesByStatus spec .unchecked).isEmpty ||
    !(collectUsedEcmModuleNamesByStatus spec .unchecked).isEmpty

/-- True when a contract depends on any foreign surface that remains assumed or unchecked. -/
def hasAssumedDependencies (spec : CompilationModel) : Bool :=
  hasDependenciesForStatusesForSite [.assumed, .unchecked]
    (collectUsedExternalAssumptions spec)
    (collectUsedEcmModules spec)

/-- Render localized unsafe-block lines for `--deny-unsafe` diagnostics. -/
def emitUnsafeBlockUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectUsageSiteSummaries spec).foldl
          (fun siteAcc site =>
            if site.unsafeBlocks.isEmpty then
              siteAcc
            else
              siteAcc ++
                site.unsafeBlocks.map (fun reason =>
                  s!"- {spec.name} [{site.kind}:{site.name}]: unsafe \"{reason}\""))
          []
      acc ++ siteLines)
    []

private def exprHasExternalCallNodeForReport : Expr → Bool
  | .call _ _ _ _ _ _ _ | .staticcall _ _ _ _ _ _
  | .delegatecall _ _ _ _ _ _ => true
  | .externalCall name _ => name != builtinExpName
  | _ => false

private def exprHasExternalCallForReport (e : Expr) : Bool :=
  e.anyDeep exprHasExternalCallNodeForReport

private def exprMayHaveExternalCallNodeForReport : Expr → Bool
  | .internalCall _ _ => true
  | e => exprHasExternalCallNodeForReport e

private def exprMayHaveExternalCallForReport (e : Expr) : Bool :=
  e.anyDeep exprMayHaveExternalCallNodeForReport

private def stmtHasExternalCallNodeForReport : Stmt → Bool
  | .externalCallBind _ _ _ | .tryExternalCallBind _ _ _ _ => true
  | .ecm _ _ => true
  | .unsafeYul fragment =>
      fragment.mechanics.contains .call ||
        fragment.mechanics.contains .staticcall ||
        fragment.mechanics.contains .delegatecall ||
        yulStmtListContainsExternalCall fragment.stmts
  | s => s.directMetadata.subexpressions.any exprHasExternalCallForReport

private def stmtHasExternalCallForReport (s : Stmt) : Bool :=
  s.anyDeep stmtHasExternalCallNodeForReport

private def stmtMayHaveExternalCallNodeForReport : Stmt → Bool
  | .internalCall _ _ | .internalCallAssign _ _ _ => true
  | .externalCallBind _ _ _ | .tryExternalCallBind _ _ _ _ => true
  | .ecm _ _ => true
  | .unsafeYul fragment =>
      fragment.mechanics.contains .call ||
        fragment.mechanics.contains .staticcall ||
        fragment.mechanics.contains .delegatecall ||
        yulStmtListContainsExternalCall fragment.stmts
  | s => s.directMetadata.subexpressions.any exprMayHaveExternalCallForReport

private def stmtMayHaveExternalCallForReport (s : Stmt) : Bool :=
  s.anyDeep stmtMayHaveExternalCallNodeForReport

private def stmtOpensReentrancyWindowNodeForReport : Stmt → Bool
  | .ecm mod args =>
      mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.call ||
        args.any exprHasExternalCallForReport
  | s => stmtHasExternalCallNodeForReport s

private def stmtIsPersistentWriteNodeForReport : Stmt → Bool
  | .setStorage _ _ | .setStorageAddr _ _ | .setStorageWord _ _ _
  | .storageArrayPush _ _ | .storageArrayPop _ | .setStorageArrayElement _ _ _
  | .setMapping _ _ _ | .setMappingWord _ _ _ _ | .setMappingPackedWord _ _ _ _ _ | .setMappingUint _ _ _
  | .setMappingChain _ _ _
  | .setMapping2 _ _ _ _ | .setMapping2Word _ _ _ _ _
  | .setStructMember _ _ _ _ | .setStructMember2 _ _ _ _ _
  | .tstore _ _ => true
  | .unsafeYul fragment =>
      !fragment.scopeEffects.storageWrites.isEmpty || fragment.mechanics.contains .tstore
  | _ => false

private def stmtIsPersistentWriteForReport (s : Stmt) : Bool :=
  s.anyDeep stmtIsPersistentWriteNodeForReport

private def stmtMayPersistentlyWriteNodeForReport : Stmt → Bool
  | .internalCall _ _ | .internalCallAssign _ _ _ => true
  | .ecm mod _ => mod.writesState
  | s => stmtIsPersistentWriteNodeForReport s

private def stmtMayPersistentlyWriteForReport (s : Stmt) : Bool :=
  s.anyDeep stmtMayPersistentlyWriteNodeForReport

private def describeWriteStmt : Stmt → String
  | .setStorage field _ => s!"setStorage {field}"
  | .setStorageAddr field _ => s!"setStorageAddr {field}"
  | .setStorageWord field wordOffset _ => s!"setStorageWord {field}[{wordOffset}]"
  | .storageArrayPush field _ => s!"storageArrayPush {field}"
  | .storageArrayPop field => s!"storageArrayPop {field}"
  | .setStorageArrayElement field _ _ => s!"setStorageArrayElement {field}"
  | .setMapping field _ _ => s!"setMapping {field}"
  | .setMappingWord field _ wordOffset _ => s!"setMappingWord {field}[{wordOffset}]"
  | .setMappingPackedWord field _ wordOffset _ _ => s!"setMappingPackedWord {field}[{wordOffset}]"
  | .setMappingUint field _ _ => s!"setMappingUint {field}"
  | .setMappingChain field _ _ => s!"setMappingChain {field}"
  | .setMapping2 field _ _ _ => s!"setMapping2 {field}"
  | .setMapping2Word field _ _ wordOffset _ => s!"setMapping2Word {field}[{wordOffset}]"
  | .setStructMember field _ memberName _ => s!"setStructMember {field}.{memberName}"
  | .setStructMember2 field _ _ memberName _ => s!"setStructMember2 {field}.{memberName}"
  | .tstore _ _ => "tstore"
  | .internalCall name _ => s!"internalCall {name}"
  | .internalCallAssign names name _ => s!"internalCallAssign {String.intercalate ", " names} := {name}"
  | .ecm mod _ => s!"ecm {mod.name}"
  | .unsafeYul fragment => s!"unsafeYul {fragment.label}"
  | other => toString (repr other)

mutual

/-- Find the first post-interaction persistent state write statement in `stmts`
    that would be flagged by `stmtListCEIViolation`, returning a concise
    human-readable summary of the offending statement and its violation reason. -/
def firstPostInteractionWriteStmt : List Stmt → Bool → Option String
  | [], _ => none
  | s :: rest, seenCall =>
      match firstInternalPostInteractionWriteStmt s seenCall with
      | some msg => some msg
      | none =>
          let isCompound := match s with
            | .ite _ _ _ | .forEach _ _ _ | .forEachSetBit _ _ _ | .forEachWhile _ _ _ _ | .unsafeBlock _ _
            | .matchAdt _ _ _ => true
            | _ => false
          let newSeenCall := seenCall || stmtMayHaveExternalCallForReport s
          if !isCompound && seenCall && stmtMayPersistentlyWriteForReport s then
            some s!"{describeWriteStmt s} (state write after external call)"
          else if !isCompound && stmtHasExternalCallForReport s && stmtIsPersistentWriteForReport s then
            some s!"{describeWriteStmt s} (state write in same statement as external call)"
          else
            firstPostInteractionWriteStmt rest newSeenCall
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; all_goals omega

def firstInternalPostInteractionWriteStmt : Stmt → Bool → Option String
  | .ite cond thenBranch elseBranch, seenCall =>
      let condSeenCall := seenCall || exprMayHaveExternalCallForReport cond
      match firstPostInteractionWriteStmt thenBranch condSeenCall with
      | some msg => some s!"in if-then branch: {msg}"
      | none =>
          match firstPostInteractionWriteStmt elseBranch condSeenCall with
          | some msg => some s!"in if-else branch: {msg}"
          | none => none
  | .forEach _ count body, seenCall | .forEachSetBit _ count body, seenCall =>
      let bodyHasCall := body.any stmtMayHaveExternalCallForReport
      let bodyHasWrite := body.any stmtMayPersistentlyWriteForReport
      if bodyHasCall && bodyHasWrite then
        let innerMsg :=
          (firstPostInteractionWriteStmt body true).getD
            "loop body contains both external call and state write"
        some s!"in loop body: {innerMsg}"
      else
        let countSeenCall := seenCall || exprMayHaveExternalCallForReport count
        match firstPostInteractionWriteStmt body countSeenCall with
        | some msg => some s!"in loop body: {msg}"
        | none => none
  | .forEachWhile _ count guard body, seenCall =>
      let bodyHasCall := body.any stmtMayHaveExternalCallForReport
      let bodyHasWrite := body.any stmtMayPersistentlyWriteForReport
      if bodyHasCall && bodyHasWrite then
        let innerMsg :=
          (firstPostInteractionWriteStmt body true).getD
            "loop body contains both external call and state write"
        some s!"in loop body: {innerMsg}"
      else
        let countSeenCall := seenCall || exprMayHaveExternalCallForReport count ||
          exprMayHaveExternalCallForReport guard
        match firstPostInteractionWriteStmt body countSeenCall with
        | some msg => some s!"in loop body: {msg}"
        | none => none
  | .unsafeBlock _ body, seenCall =>
      match firstPostInteractionWriteStmt body seenCall with
      | some msg => some s!"in unsafe block: {msg}"
      | none => none
  | .matchAdt _ scrutinee branches, seenCall =>
      let scrutineeSeenCall := seenCall || exprMayHaveExternalCallForReport scrutinee
      firstMatchBranchesPostInteractionWriteStmt branches scrutineeSeenCall
  | .unsafeYul fragment, seenCall =>
      let fragmentCalls :=
        fragment.mechanics.contains .call ||
          fragment.mechanics.contains .staticcall ||
          fragment.mechanics.contains .delegatecall ||
          yulStmtListContainsExternalCall fragment.stmts
      let fragmentWrites :=
        !fragment.scopeEffects.storageWrites.isEmpty ||
          fragment.mechanics.contains .storageWrite ||
          fragment.mechanics.contains .tstore
      if (seenCall || fragmentCalls) && fragmentWrites then
        some s!"unsafeYul {fragment.label} (raw Yul fragment writes state after an external call)"
      else
        none
  | _, _ => none
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

def firstMatchBranchesPostInteractionWriteStmt :
    List (String × List String × List Stmt) → Bool → Option String
  | [], _ => none
  | (variantName, _, body) :: rest, seenCall =>
      match firstPostInteractionWriteStmt body seenCall with
      | some msg => some s!"in match branch '{variantName}': {msg}"
      | none => firstMatchBranchesPostInteractionWriteStmt rest seenCall
termination_by bs => sizeOf bs
decreasing_by all_goals simp_wf; all_goals omega

end

private def describeReentrancyWindowStmt : Stmt → String
  | .externalCallBind vars externalName _ =>
      s!"externalCallBind {String.intercalate ", " vars} := {externalName}"
  | .tryExternalCallBind successVar vars externalName _ =>
      s!"tryExternalCallBind {successVar}, {String.intercalate ", " vars} := {externalName}"
  | .ecm mod _ => s!"ecm {mod.name}"
  | .unsafeYul fragment => s!"unsafeYul {fragment.label}"
  | other => describeWriteStmt other

/-- Find the first statement in `stmts` that opens a cross-function reentrancy window. -/
def firstReentrancyWindowStmt (stmts : List Stmt) : Option String :=
  Stmt.foldList
    (fun acc stmt _ =>
      match acc with
      | some _ => acc
      | none =>
          if stmtOpensReentrancyWindowNodeForReport stmt then
            some (describeReentrancyWindowStmt stmt)
          else
            none)
    none
    stmts

/-- Summary of a static analysis opt-out annotation (`allow_post_interaction_writes`,
    `reentrancy_trusted`, or `reentrancy_adversarial`) and the statement it suppressed. -/
structure StaticOptOutEntry where
  function : String
  isInternal : Bool
  optOut : String
  firstPostInteractionWrite : String
  suppressedStatement : String

/-- Collect all static lint opt-outs declared on functions in `spec`. -/
def collectStaticOptOuts (spec : CompilationModel) : List StaticOptOutEntry :=
  spec.functions.flatMap fun fn =>
    let postInteractionEntries :=
      if fn.allowPostInteractionWrites then
        let stmtSummary :=
          (firstPostInteractionWriteStmt fn.body false).getD "none (redundant opt-out)"
        [{ function := fn.name
           isInternal := fn.isInternal
           optOut := "allow_post_interaction_writes"
           firstPostInteractionWrite := stmtSummary
           suppressedStatement := stmtSummary }]
      else
        []
    let reentrancyTrustedEntries :=
      if fn.reentrancyTrusted then
        let stmtSummary :=
          if fn.isView || fn.isPure || fn.nonReentrantLock.isSome then
            "none (redundant opt-out)"
          else
            (firstReentrancyWindowStmt fn.body).getD "none (redundant opt-out)"
        [{ function := fn.name
           isInternal := fn.isInternal
           optOut := "reentrancy_trusted"
           firstPostInteractionWrite := "none"
           suppressedStatement := stmtSummary }]
      else
        []
    let reentrancyAdversarialEntries :=
      if fn.reentrancyAdversarial then
        let stmtSummary :=
          if fn.isView || fn.isPure || fn.nonReentrantLock.isSome then
            "none (redundant opt-out)"
          else
            (firstReentrancyWindowStmt fn.body).getD "none (redundant opt-out)"
        [{ function := fn.name
           isInternal := fn.isInternal
           optOut := "reentrancy_adversarial"
           firstPostInteractionWrite := "none"
           suppressedStatement := stmtSummary }]
      else
        []
    postInteractionEntries ++ reentrancyTrustedEntries ++ reentrancyAdversarialEntries

private def staticOptOutJson (entry : StaticOptOutEntry) : String :=
  jsonObject [
    ("function", jsonString entry.function),
    ("isInternal", if entry.isInternal then "true" else "false"),
    ("optOut", jsonString entry.optOut),
    ("firstPostInteractionWrite", jsonString entry.firstPostInteractionWrite),
    ("suppressedStatement", jsonString entry.suppressedStatement)
  ]

private def exprUsesInternalHelperCallForReportNode : Expr → Bool
  | .internalCall _ _ => true
  | _ => false

private def exprUsesInternalHelperCallForReport (expr : Expr) : Bool :=
  expr.anyDeep exprUsesInternalHelperCallForReportNode

private def stmtUsesStopNodeForReport : Stmt → Bool
  | .stop => true
  | _ => false

private def stmtUsesReturnFamilyNodeForReport : Stmt → Bool
  | .return _ | .returnValues _ | .returnArray _ | .returnBytes _
  | .returnStorageWords _ | .returnCodeData _ => true
  | _ => false

private def stmtUsesInternalHelperCallNodeForReport : Stmt → Bool
  | .internalCall _ _ | .internalCallAssign _ _ _ => true
  | stmt => stmt.directMetadata.subexpressions.any exprUsesInternalHelperCallForReport

private def stmtUsesUnsafeBlockNodeForReport : Stmt → Bool
  | .unsafeBlock _ _ => true
  | _ => false

private def stmtUsesUnsafeYulNodeForReport : Stmt → Bool
  | .unsafeYul _ => true
  | _ => false

private def stmtUsesMatchAdtNodeForReport : Stmt → Bool
  | .matchAdt _ _ _ => true
  | _ => false

/-- Classify why an internal helper body falls outside the Layer 3 proved helper boundary
    (`stmtListUsesStop` / `stmtListUsesReturnFamily`). Empty list means `"inside"`. -/
def classifyHelperBoundaryReasons (stmts : List Stmt) : List String :=
  (if Stmt.anyDeepList stmtUsesStopNodeForReport stmts then ["usesStop"] else []) ++
  (if Stmt.anyDeepList stmtUsesReturnFamilyNodeForReport stmts then ["usesReturnFamily"] else []) ++
  (if Stmt.anyDeepList stmtUsesInternalHelperCallNodeForReport stmts then ["usesInternalHelperCall"] else []) ++
  (if Stmt.anyDeepList stmtUsesUnsafeBlockNodeForReport stmts then ["unsafeBlock"] else []) ++
  (if Stmt.anyDeepList stmtUsesUnsafeYulNodeForReport stmts then ["unsafeYul"] else []) ++
  (if Stmt.anyDeepList stmtUsesMatchAdtNodeForReport stmts then ["matchAdt"] else [])

structure HelperBoundaryEntry where
  name : String
  status : String
  reasons : List String

/-- Classify all internal helpers (`fn.isInternal = true`) in `spec` as `"inside"`
    or `"outside"` the Layer 3 proved helper boundary. -/
def collectHelperBoundaryClassifications (spec : CompilationModel) : List HelperBoundaryEntry :=
  (spec.functions.filter (·.isInternal)).map fun fn =>
    let reasons := classifyHelperBoundaryReasons fn.body
    { name := fn.name
      status := if reasons.isEmpty then "inside" else "outside"
      reasons := reasons }

private def collectDirectInternalCallNamesExpr (expr : Expr) : List String :=
  let here :=
    match expr with
    | .internalCall calleeName _ => [calleeName]
    | _ => []
  here ++ expr.children.attach.flatMap (fun ⟨child, hchild⟩ =>
    have := Expr.children_sizeOf_lt expr child hchild
    collectDirectInternalCallNamesExpr child)
termination_by sizeOf expr

private def collectDirectInternalCallNamesStmts (stmts : List Stmt) : List String :=
  dedupPreserve <|
    Stmt.foldList
      (fun acc stmt md =>
        let direct :=
          match stmt with
          | .internalCall calleeName _ => [calleeName]
          | .internalCallAssign _ calleeName _ => [calleeName]
          | _ => []
        acc ++ direct ++ md.subexpressions.flatMap collectDirectInternalCallNamesExpr)
      []
      stmts

private def expandTransitiveInternalCalls
    (internalFunctions : List FunctionSpec) : Nat → List String → List String
  | 0, current => current
  | fuel + 1, current =>
      let next :=
        dedupPreserve <|
          current ++
            current.flatMap (fun calleeName =>
              match internalFunctions.find? (fun fn => fn.name == calleeName) with
              | some callee => collectDirectInternalCallNamesStmts callee.body
              | none => [])
      if next.length == current.length then
        current
      else
        expandTransitiveInternalCalls internalFunctions fuel next

/-- Collect all internal helper names transitively reachable from `stmts`. -/
def collectTransitiveInternalCalls (spec : CompilationModel) (stmts : List Stmt) : List String :=
  let internalFunctions := spec.functions.filter (·.isInternal)
  let direct := collectDirectInternalCallNamesStmts stmts
  expandTransitiveInternalCalls internalFunctions (internalFunctions.length + 1) direct

structure EntrypointOutsideHelpersEntry where
  kind : String
  name : String
  outsideHelpers : List HelperBoundaryEntry

/-- Collect all entrypoints (constructor or external functions) that transitively call
    any `"outside"` internal helper. -/
def collectEntrypointsReachingOutsideHelpers (spec : CompilationModel) :
    List EntrypointOutsideHelpersEntry :=
  let helpers := collectHelperBoundaryClassifications spec
  let outsideHelpersFor (stmts : List Stmt) : List HelperBoundaryEntry :=
    let reachable := collectTransitiveInternalCalls spec stmts
    helpers.filter (fun h => h.status == "outside" && reachable.contains h.name)
  let ctorEntries :=
    match spec.constructor with
    | some ctor =>
        let reached := outsideHelpersFor ctor.body
        if reached.isEmpty then [] else
          [{ kind := "constructor", name := "constructor", outsideHelpers := reached }]
    | none => []
  let fnEntries :=
    (spec.functions.filter (fun fn => !fn.isInternal)).foldl
      (fun (acc : List EntrypointOutsideHelpersEntry) fn =>
        let reached := outsideHelpersFor fn.body
        if reached.isEmpty then acc else
          acc ++ [{ kind := "function", name := fn.name, outsideHelpers := reached }])
      []
  ctorEntries ++ fnEntries

private def helperBoundaryJson (entry : HelperBoundaryEntry) : String :=
  jsonObject [
    ("name", jsonString entry.name),
    ("status", jsonString entry.status),
    ("reasons", jsonArray (entry.reasons.map jsonString))
  ]

private def entrypointOutsideHelpersJson (entry : EntrypointOutsideHelpersEntry) : String :=
  jsonObject [
    ("kind", jsonString entry.kind),
    ("name", jsonString entry.name),
    ("outsideHelpers", jsonArray (entry.outsideHelpers.map (fun h => jsonString h.name)))
  ]

/-- Render localized outside-boundary internal-helper lines for `--strict-boundary` diagnostics. -/
def emitOutsideBoundaryHelperUsageSiteLines (specs : List CompilationModel) : List String :=
  specs.foldl
    (fun acc spec =>
      let siteLines :=
        (collectEntrypointsReachingOutsideHelpers spec).map (fun site =>
          let renderedHelpers :=
            site.outsideHelpers.map (fun h =>
              s!"{h.name} (outside: {String.intercalate ", " h.reasons})")
          s!"- {spec.name} [{site.kind}:{site.name}]: {String.intercalate "; " renderedHelpers}")
      acc ++ siteLines)
    []

/-- Render the machine-readable trust report consumed by CLI/tests. -/
def emitTrustReportJson (specs : List CompilationModel) : String :=
  jsonObject [
    ("contracts", jsonArray (specs.map contractJson))
  ]
where
  contractJson (spec : CompilationModel) : String :=
    jsonObject [
      ("contract", jsonString spec.name),
      ("modeledLowLevelMechanics", jsonArray ((collectLowLevelMechanics spec).map jsonString)),
      ("notModeledEventEmission", jsonArray ((collectEventEmissionMechanics spec).map jsonString)),
      ("notModeledProxyUpgradeability", jsonArray ((collectProxyUpgradeabilityMechanics spec).map jsonString)),
      ("partiallyModeledLinearMemoryMechanics", jsonArray ((collectLinearMemoryMechanics spec).map jsonString)),
      ("partiallyModeledRuntimeIntrospection", jsonArray ((collectRuntimeIntrospectionMechanics spec).map jsonString)),
      ("axiomatizedPrimitives", jsonArray ((collectAxiomatizedPrimitives spec).map jsonString)),
      ("boundaryClasses", jsonArray ((boundaryClassesForSpec spec).map jsonString)),
      ("localObligations", jsonArray ((collectLocalObligations spec).map localObligationJson)),
      ("unsafeBlocks", jsonArray ((collectUnsafeBlockReasons spec).map jsonString)),
      ("staticOptOuts", jsonArray ((collectStaticOptOuts spec).map staticOptOutJson)),
      ("proofStatus", proofStatusJson spec),
      ("hasUncheckedDependencies", if hasUncheckedDependencies spec then "true" else "false"),
      ("proofBoundary", jsonObject [
        ("compilerModelsMechanics", "true"),
        ("proofInterpretersModelMechanics", "false"),
        ("calleeBehaviorRequiresAssumptions", "true"),
        ("helpers", jsonArray ((collectHelperBoundaryClassifications spec).map helperBoundaryJson)),
        ("entrypointsReachingOutsideHelpers",
          jsonArray ((collectEntrypointsReachingOutsideHelpers spec).map entrypointOutsideHelpersJson))
      ]),
      ("usageSites", usageSitesJson spec),
      ("externalAssumptions", jsonObject [
        ("axiomatizedPrimitives",
          jsonArray ((collectAxiomatizedPrimitives spec).map primitiveAssumptionJson)),
        ("linkedExternals", jsonArray ((collectUsedExternalAssumptions spec).map assumptionJson)),
        ("ecmAxioms", jsonArray ((collectEcmAxioms spec).map ecmJson)),
        ("ecmModules", jsonArray ((collectUsedEcmModules spec).map ecmModuleJson)),
        ("externalSummaries", jsonArray ((collectUsedEcmModules spec).map (fun mod =>
          externalSummaryJson mod.externalSummary)))
      ])
    ]

/-- Render a flat machine-readable assumption inventory for audit workflows. -/
def emitAssumptionReportJson (specs : List CompilationModel) : String :=
  jsonObject [
    ("contracts", jsonArray (specs.map contractJson))
  ]
where
  contractJson (spec : CompilationModel) : String :=
    jsonObject [
      ("contract", jsonString spec.name),
      ("entries", jsonArray ((assumptionReportEntries spec).map assumptionReportEntryJson)),
      ("undischarged", jsonArray ((undischargedAssumptionReportEntries spec).map assumptionReportEntryJson))
    ]

/-! ## Verified ECM Shim Trust-Surface Accounting (Phase 4 Track D1) -/

/-- Predicate checking whether an `ECM.ExternalCallModule` has `.proved` status. -/
def isProvedEcmModule (mod : ECM.ExternalCallModule) : Bool :=
  mod.proofStatus == .proved

/-- Predicate checking whether an `ECM.ExternalCallModule` remains assumed or unchecked. -/
def ecmModuleAddsAssumedDependency (mod : ECM.ExternalCallModule) : Bool :=
  mod.proofStatus != .proved

/-- Count of undischarged (`status != .proved`) assumption-report entries contributed by
`mod` (`ecmModule` + `externalSummary` + `mod.axioms.length` `ecmAxiom` entries). -/
def ecmModuleAssumedEntriesCount (mod : ECM.ExternalCallModule) : Nat :=
  if mod.proofStatus == .proved then 0 else 2 + mod.axioms.length

/-- Filter a list of `ECM.ExternalCallModule`s to those that remain assumed or unchecked. -/
def filterAssumedOrUncheckedEcmModules
    (modules : List ECM.ExternalCallModule) : List ECM.ExternalCallModule :=
  modules.filter ecmModuleAddsAssumedDependency

/-- Check whether every ECM module in `modules` has `.proved` status. -/
def allEcmModulesProved (modules : List ECM.ExternalCallModule) : Bool :=
  modules.all isProvedEcmModule

/-- Promoting any ECM module via `withProvedStatus` satisfies `isProvedEcmModule`. -/
@[simp] theorem isProvedEcmModule_withProvedStatus (mod : ECM.ExternalCallModule) :
    isProvedEcmModule mod.withProvedStatus = true := rfl

/-- Promoting any ECM module via `provedModule` satisfies `isProvedEcmModule`. -/
@[simp] theorem isProvedEcmModule_provedModule (mod : ECM.ExternalCallModule) :
    isProvedEcmModule (ECM.provedModule mod) = true := rfl

/-- Any `.proved` ECM module adds zero assumed or unchecked dependency flags. -/
@[simp] theorem ecmModuleAddsAssumedDependency_of_proved
    {mod : ECM.ExternalCallModule} (h : mod.proofStatus = .proved) :
    ecmModuleAddsAssumedDependency mod = false := by
  unfold ecmModuleAddsAssumedDependency
  rw [h]
  rfl

/-- Promoting an ECM module with `withProvedStatus` clears its assumed-dependency flag. -/
@[simp] theorem ecmModuleAddsAssumedDependency_withProvedStatus
    (mod : ECM.ExternalCallModule) :
    ecmModuleAddsAssumedDependency mod.withProvedStatus = false := rfl

/-- Any `.proved` ECM module contributes zero undischarged assumption-report entries. -/
@[simp] theorem ecmModuleAssumedEntriesCount_of_proved
    {mod : ECM.ExternalCallModule} (h : mod.proofStatus = .proved) :
    ecmModuleAssumedEntriesCount mod = 0 := by
  unfold ecmModuleAssumedEntriesCount
  rw [h]
  rfl

/-- Promoting an ECM module with `withProvedStatus` yields zero undischarged trust entries. -/
@[simp] theorem ecmModuleAssumedEntriesCount_withProvedStatus
    (mod : ECM.ExternalCallModule) :
    ecmModuleAssumedEntriesCount mod.withProvedStatus = 0 := rfl

/-- Promoting an ECM module with `provedModule` yields zero undischarged trust entries. -/
@[simp] theorem ecmModuleAssumedEntriesCount_provedModule
    (mod : ECM.ExternalCallModule) :
    ecmModuleAssumedEntriesCount (ECM.provedModule mod) = 0 := rfl

/-- A `.proved` ECM module is dropped by `filterAssumedOrUncheckedEcmModules`. -/
@[simp] theorem filterAssumedOrUncheckedEcmModules_cons_proved
    {mod : ECM.ExternalCallModule} (rest : List ECM.ExternalCallModule)
    (h : mod.proofStatus = .proved) :
    filterAssumedOrUncheckedEcmModules (mod :: rest) =
      filterAssumedOrUncheckedEcmModules rest := by
  unfold filterAssumedOrUncheckedEcmModules
  rw [List.filter_cons_of_neg]
  simp [ecmModuleAddsAssumedDependency_of_proved h]

/-- A singleton list containing a `.proved` ECM module filters to the empty list. -/
@[simp] theorem filterAssumedOrUncheckedEcmModules_singleton_proved
    {mod : ECM.ExternalCallModule} (h : mod.proofStatus = .proved) :
    filterAssumedOrUncheckedEcmModules [mod] = [] := by
  simpa [filterAssumedOrUncheckedEcmModules] using
    filterAssumedOrUncheckedEcmModules_cons_proved [] h

/-- A singleton list promoted with `withProvedStatus` filters to the empty list. -/
@[simp] theorem filterAssumedOrUncheckedEcmModules_withProvedStatus
    (mod : ECM.ExternalCallModule) :
    filterAssumedOrUncheckedEcmModules [mod.withProvedStatus] = [] := rfl

/-- `ECM.eip712EcrecoverModule` adds zero assumed trust-surface entries (`#2002`). -/
@[simp] theorem eip712EcrecoverModule_adds_zero_assumed_entries (resultVar : String) :
    ecmModuleAssumedEntriesCount (ECM.eip712EcrecoverModule resultVar) = 0 := rfl

/-- `ECM.sstore2CodeDataModule` adds zero assumed trust-surface entries (`#2023`). -/
@[simp] theorem sstore2CodeDataModule_adds_zero_assumed_entries (resultVar : String) :
    ecmModuleAssumedEntriesCount (ECM.sstore2CodeDataModule resultVar) = 0 := rfl

/-- `ECM.dynamicStructEventModule` adds zero assumed trust-surface entries (`#2000`). -/
@[simp] theorem dynamicStructEventModule_adds_zero_assumed_entries
    (eventName : String) (topicCount : Nat) :
    ecmModuleAssumedEntriesCount (ECM.dynamicStructEventModule eventName topicCount) = 0 := rfl

/-- `ECM.solcOutlinedHelperModule` adds zero assumed trust-surface entries
(`#2058`, `#2059`, `#2071`, `#1982`). -/
@[simp] theorem solcOutlinedHelperModule_adds_zero_assumed_entries
    (helperName resultVar : String) (numArgs : Nat) :
    ecmModuleAssumedEntriesCount
      (ECM.solcOutlinedHelperModule helperName resultVar numArgs) = 0 := rfl

/-! ## Exhaustive `collectLowLevelExprMechanics` Soundness Theorems -/

/-- Every `.externalCall` expression records `"externalCall"` in `collectLowLevelExprMechanics`. -/
@[simp] theorem collectLowLevelExprMechanics_externalCall_mem
    (name : String) (args : List Expr) :
    "externalCall" ∈ collectLowLevelExprMechanics (.externalCall name args) := by
  rw [collectLowLevelExprMechanics]
  exact List.Mem.head _

/-- Any low-level mechanic present in an `.externalCall` argument is preserved by
    `collectLowLevelExprMechanics (.externalCall name args)`. -/
theorem collectLowLevelExprMechanics_externalCall_arg_mem
    {name : String} {args : List Expr} {arg : Expr} {m : String}
    (harg : arg ∈ args) (hm : m ∈ collectLowLevelExprMechanics arg) :
    m ∈ collectLowLevelExprMechanics (.externalCall name args) := by
  rw [collectLowLevelExprMechanics]
  apply List.Mem.tail
  change m ∈ args.attach.flatMap (fun ⟨child, hchild⟩ =>
    have := List.sizeOf_lt_of_mem hchild
    collectLowLevelExprMechanics child)
  rw [List.mem_flatMap]
  exact ⟨⟨arg, harg⟩, List.mem_attach _ _, hm⟩

/-- Every `.call` expression records `"call"` in `collectLowLevelExprMechanics`. -/
@[simp] theorem collectLowLevelExprMechanics_call_mem
    (gas target value inOffset inSize outOffset outSize : Expr) :
    "call" ∈ collectLowLevelExprMechanics
      (.call gas target value inOffset inSize outOffset outSize) := by
  rw [collectLowLevelExprMechanics]
  exact List.Mem.head _

/-- Every `.staticcall` expression records `"staticcall"` in `collectLowLevelExprMechanics`. -/
@[simp] theorem collectLowLevelExprMechanics_staticcall_mem
    (gas target inOffset inSize outOffset outSize : Expr) :
    "staticcall" ∈ collectLowLevelExprMechanics
      (.staticcall gas target inOffset inSize outOffset outSize) := by
  rw [collectLowLevelExprMechanics]
  exact List.Mem.head _

/-- Every `.delegatecall` expression records `"delegatecall"` in `collectLowLevelExprMechanics`. -/
@[simp] theorem collectLowLevelExprMechanics_delegatecall_mem
    (gas target inOffset inSize outOffset outSize : Expr) :
    "delegatecall" ∈ collectLowLevelExprMechanics
      (.delegatecall gas target inOffset inSize outOffset outSize) := by
  rw [collectLowLevelExprMechanics]
  exact List.Mem.head _

/-- `collectLowLevelExprMechanics` distributes over `.forkIfAtLeast` branches. -/
theorem collectLowLevelExprMechanics_forkIfAtLeast_mem
    (fork : Verity.Core.Intrinsics.HardFork) (thenExpr elseExpr : Expr) (m : String) :
    m ∈ collectLowLevelExprMechanics (.forkIfAtLeast fork thenExpr elseExpr) ↔
      m ∈ collectLowLevelExprMechanics thenExpr ∨ m ∈ collectLowLevelExprMechanics elseExpr := by
  rw [collectLowLevelExprMechanics, List.mem_append]

end Compiler.CompilationModel
