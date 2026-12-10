import Compiler.Proofs.SolidityImport.SolAST.CertSound

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.Compose

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout

variable {errs : List ErrorDef}

/-!
# Stage 3 Invariant Composition & End-to-End Concrete Verification (`Compose`)

This module completes WP-3B by providing:
1. **Constructive non-vacuity** (`trivialAssumedSemantics`, `assumedSemantics_inhabited`,
   `assumedOracleConsistent_proved_inhabited`, `trivialKeccakOracle`,
   `trivialKeccakOracle_consistent`): proves that every semantic oracle hypothesis of
   `verifySolAstCert_sound` is constructively inhabited.
2. **Invariant lifting** (`denote_invariant_lifts_to_solAST` and zero-assumption
   `denote_invariant_lifts_to_solAST_proved`): composes `CertSound.verifySolAstCert_sound`
   with `ModularCalls.evalEntry_preserves_storageInvariant_of_allEntryPointsPreserveWith`
   so any `StorageOnlyInvariant P` proved on the Verity `CompilationModel` lifts directly
   to `SolAST.evalEntry` on the verified Solidity contract.
3. **Kernel-checked concrete end-to-end test** (`testContract_cert_valid`, proved by pure
   kernel `decide`): exercises ERC-7201 root, packed `uint128` storage read/write,
   checked `uint128` addition, and custom error revert.
4. **Kernel-checked mutant rejection** (`mutant_op_rejected`, `mutant_slot_rejected`,
   `mutant_assumed_on_core_rejected`, all proved by `decide`).
-/

/-! ## 1. Constructive Non-Vacuity Witnesses -/

/-- Constructive default `AssumedSemantics` oracle (always reverts with empty data).
    For `.proved` certificates (`fc.assumedTags = []`), this oracle is never invoked. -/
def trivialAssumedSemantics : AssumedSemantics where
  evalExpr := fun _ _ _ => .inr []
  evalStmt := fun _ _ _ st => .rev [] st.exec.checkpoint

instance assumedSemantics_inhabited : Inhabited AssumedSemantics :=
  ⟨trivialAssumedSemantics⟩

/-- Constructive non-vacuity of `AssumedOracleConsistent` for `.proved` certificates
    (zero assumed leaves): `trivialAssumedSemantics` witnesses `AssumedOracleConsistent`. -/
theorem assumedOracleConsistent_proved_inhabited
    (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (fields : List Field)
    (initialWorld : Verity.ContractState) (fc : FnCert)
    (hEmpty : collectAssumedTagsStmt fc.bodyCert = []) :
    ∃ assumed : AssumedSemantics,
      AssumedOracleConsistent assumed c errs oracle fields initialWorld fc :=
  ⟨trivialAssumedSemantics,
    (assumedOracleConsistent_of_empty trivialAssumedSemantics c oracle fields initialWorld
      { fc with assumedTags := [] } rfl hEmpty.symm).mpr trivial⟩

/-- Constructive `DenoteOracle` witness (constant zero) proving that
    `KeccakLocal oracle ∧ MappingSlotConsistent oracle` is non-vacuous. -/
def trivialKeccakOracle : DenoteOracle where
  mappingSlot := fun _ _ => 0
  keccakMemorySlice := fun _ _ _ => 0

theorem trivialKeccakOracle_consistent :
    KeccakLocal trivialKeccakOracle ∧ MappingSlotConsistent trivialKeccakOracle := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro _ _ _; change 0 < 2 ^ 256; decide
  · intro _ _ _; rfl
  · intro _ _ _ _; rfl
  · intro _ _; rfl

/-- The conclusion of `verifySolAstCert_sound`, named: every certified entry point of `model`
    refines its `SolAST` function. -/
def SolAstCertRefines (c : SolContract) (model : CompilationModel) (cert : ContractCert) :
    Prop :=
  ∀ fc ∈ cert.fnCerts,
    verifyFnCert c model fc = true ∧
    ∀ {oracle : DenoteOracle} {assumed : AssumedSemantics}
      {fn : SolFunction} {fnSpec : FunctionSpec}
      {argWords : List Word} {sState : SolState}
      {world : Verity.ContractState} {bindings : Env}
      {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256},
      c.findFn? fc.fnName = some fn →
      model.functions.find? (·.name == fc.fnName) = some fnSpec →
      KeccakLocal oracle →
      MappingSlotConsistent oracle →
      AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
        (beginTransaction world) fc →
      InitialWorldAligned sState world immutables →
      DecodedCall fnSpec world bindings →
      paramsInRange fn.params argWords = true →
      (∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
        argWords[i].val = Denote.wordNormalize world.calldata[i]) →
      (fc.callvalueInDispatcher = true → world.msgValue.val = 0) →
      ∃ frameRes,
        executeBody oracle (Denote.effectiveFields model) world bindings
          fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
        SolOutcomeRefinesFrameResult sState.exec.contractAddress
          (evalEntry fc.fuel c oracle assumed fn argWords sState)
          frameRes

/-- `verifySolAstCert_sound` with its conclusion named `SolAstCertRefines`. -/
theorem verifySolAstCert_refines {c : SolContract} {model : CompilationModel}
    {cert : ContractCert} (hVer : verifySolAstCert c model cert = true) :
    SolAstCertRefines c model cert :=
  verifySolAstCert_sound hVer

/-! ## 2. Storage-Only Invariant Lifting from Verity `CompilationModel` to `SolAST` -/

/-- End-to-end compositional invariant lifting (`denote_invariant_lifts_to_solAST`):
    Given a verified `SolAST` contract certificate (`verifySolAstCert c model cert = true`)
    and a storage-only invariant `P` preserved by all public entry points of `model`
    (`AllEntryPointsPreserveWith`), `P` lifts to `SolAST.evalEntry` for every certified
    public function `fc ∈ cert.fnCerts` across both `.ret` and `.rev` outcomes! -/
theorem denote_invariant_lifts_to_solAST
    {P : Verity.ContractState → Prop}
    {c : SolContract} {model : CompilationModel} {cert : ContractCert}
    {fc : FnCert} {fn : SolFunction} {fnSpec : FunctionSpec}
    {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {admits : FunctionSpec → Verity.ContractState → Prop}
    (hCert : verifySolAstCert c model cert = true)
    (hFcMem : fc ∈ cert.fnCerts)
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec)
    (hPub : fnSpec.isInternal = false)
    (hSlotOnly : StorageOnlyInvariant P)
    (hAllPres : AllEntryPointsPreserveWith oracle byteCalls model P immutables admits)
    (hAdmit : admits fnSpec world)
    (hK : KeccakLocal oracle)
    (hM : MappingSlotConsistent oracle)
    (hAss : AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
      (beginTransaction world) fc)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0)
    (hPre : SolExecStorageInvariant P sState.exec) :
    SolOutcomePreservesStorageInvariant P sState.exec.contractAddress
      (evalEntry fc.fuel c oracle assumed fn argWords sState) := by
  have hFnVer : verifyFnCert c model fc = true := by
    unfold verifySolAstCert at hCert
    simp only [Bool.and_eq_true, List.all_eq_true] at hCert
    exact hCert.2 fc hFcMem
  have hMem : fnSpec ∈ model.functions := List.mem_of_find?_eq_some hFindVer
  have hEntryRef := (verifySolAstCert_sound hCert fc hFcMem).2 (byteCalls := byteCalls)
    hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq hCallvalue
  exact evalEntry_preserves_storageInvariant_of_allEntryPointsPreserveWith
    hSlotOnly hInit hAllPres hMem hPub rfl hAdmit hDecoded hPre hEntryRef

/-- Zero-assumption `.proved` invariant lifting (`denote_invariant_lifts_to_solAST_proved`):
    When `fc.assumedTags = []`, `denote_invariant_lifts_to_solAST` holds for EVERY
    `assumed : AssumedSemantics` with ZERO `AssumedOracleConsistent` hypothesis! -/
theorem denote_invariant_lifts_to_solAST_proved
    {P : Verity.ContractState → Prop}
    {c : SolContract} {model : CompilationModel} {cert : ContractCert}
    {fc : FnCert} {fn : SolFunction} {fnSpec : FunctionSpec}
    {oracle : DenoteOracle} (assumed : AssumedSemantics)
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {admits : FunctionSpec → Verity.ContractState → Prop}
    (hCert : verifySolAstCert c model cert = true)
    (hFcMem : fc ∈ cert.fnCerts)
    (hProved : fc.assumedTags = [])
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec)
    (hPub : fnSpec.isInternal = false)
    (hSlotOnly : StorageOnlyInvariant P)
    (hAllPres : AllEntryPointsPreserveWith oracle byteCalls model P immutables admits)
    (hAdmit : admits fnSpec world)
    (hK : KeccakLocal oracle)
    (hM : MappingSlotConsistent oracle)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0)
    (hPre : SolExecStorageInvariant P sState.exec) :
    SolOutcomePreservesStorageInvariant P sState.exec.contractAddress
      (evalEntry fc.fuel c oracle assumed fn argWords sState) := by
  have hFnVer : verifyFnCert c model fc = true := by
    unfold verifySolAstCert at hCert
    simp only [Bool.and_eq_true, List.all_eq_true] at hCert
    exact hCert.2 fc hFcMem
  have hMem : fnSpec ∈ model.functions := List.mem_of_find?_eq_some hFindVer
  have hEntryRef := verifyFnCert_sound_proved (byteCalls := byteCalls) assumed
    hFnVer hProved hFindSol hFindVer hK hM hInit hDecoded hRange hArgsEq hCallvalue
  exact evalEntry_preserves_storageInvariant_of_allEntryPointsPreserveWith
    hSlotOnly hInit hAllPres hMem hPub rfl hAdmit hDecoded hPre hEntryRef

/-! ## 3. Kernel-Checked Concrete End-to-End Test (pure kernel `decide`)

Exercises all four Stage-3 features in a single zero-assumption (`.proved`) contract:
1. ERC-7201 storage namespace root (`SolExpr.erc7201Root`),
2. Packed `uint128` storage read + write (`PackedBits := { offset := 0, width := 128 }`),
3. Checked `uint128` addition (`SolBinOp.add`, `checked := true`),
4. Custom error guard (`NullAmount`, `SolStmt.reqError` ↔ `Stmt.requireError`). -/

def testRawField : String := "__raw_storage"
def testRootSlotNat : Nat := 0x12345678
def testRootSlot : Word := Word.ofNatModulo testRootSlotNat
def testPackedBits : PackedBits := { offset := 0, width := 128 }

def testNullAmountError : ErrorDef :=
  { name := "NullAmount", params := [] }

def testRootExprSol : SolExpr :=
  .erc7201Root testRootSlot "verity.test.vault"

def testReadSol : SolExpr :=
  .storageRead testRootExprSol (some testPackedBits) (.uintN 128)

def testAddExprSol : SolExpr :=
  .binOp .add (.uintN 128) true testReadSol (.var "delta" (.uintN 128))

def testAddFnSol : SolFunction :=
  { name := "addPacked"
    visibility := .external_
    isPayable := false
    params := [{ name := "delta", ty := .uintN 128 }]
    returns := []
    modifiers := []
    body :=
      [ .reqError
          (.binOp .neq (.uintN 128) false (.var "delta" (.uintN 128)) (.lit Word.zero (.uintN 128)))
          "NullAmount" []
      , .storageWrite testRootExprSol (some testPackedBits) (.uintN 128) testAddExprSol ] }

def testContract : SolContract :=
  { name := "TestPackedVault"
    solcVersion := "0.8.35"
    errors := [testNullAmountError]
    functions := [testAddFnSol] }

def testDeltaCleanVer : Expr :=
  .bitAnd (.localVar "delta") (.literal (2 ^ 128 - 1))

def testReadExprVer : Expr :=
  .bitAnd (.storageArrayElement testRawField (.literal testRootSlotNat)) (.literal (2 ^ 128 - 1))

def testAddGuardStmtVer : Stmt :=
  .ite
    (.lt (.literal (2 ^ 128 - 1)) (.add testReadExprVer testDeltaCleanVer))
    [.panic .arithmeticOverflow]
    [.assignVar "__sum" (.add testReadExprVer testDeltaCleanVer)]

def testAddFnVer : FunctionSpec :=
  { name := "addPacked"
    params := [{ name := "delta", ty := .uintN 128 }]
    returnType := none
    isInternal := false
    body :=
      [ nonpayableGuardStmt
      , .requireError (.logicalNot (.eq testDeltaCleanVer (.literal 0))) "NullAmount" []
      , testAddGuardStmtVer
      , .letVar "__cur" (.storageArrayElement testRawField (.literal testRootSlotNat))
      , .setStorageArrayElement testRawField (.literal testRootSlotNat)
          (packedWriteExprOffsetZero testPackedBits (.localVar "__cur") (.localVar "__sum"))
      , .stop ] }

def testModel : CompilationModel :=
  { name := "TestPackedVault"
    fields := [{ name := testRawField, ty := .uint256, slot := some 0 }]
    constructor := none
    errors := [testNullAmountError]
    functions := [testAddFnVer] }

def testBodyCert : StmtCert :=
  .seq
    (.reqErrorDirect (.binOpPure (.var "delta" true) .lit) .nil)
    (.seq
      (.storageWritePacked
        .erc7201Root
        (.binOpCheckedArith (.storageReadPacked .erc7201Root true) (.var "delta" true) "__sum" none)
        "" "__cur" true)
      .nil)

def testFnCert : FnCert :=
  { fnName := "addPacked"
    rawStorageField := testRawField
    fuel := 16
    hasNonpayableGuard := true
    paramBindings := [("delta", "delta")]
    bodyCert := testBodyCert
    assumedTags := [] }

def testCert : ContractCert :=
  { contractName := "TestPackedVault"
    solcVersion := "0.8.35"
    fnCerts := [testFnCert] }

/-- Kernel-checked (`decide`) end-to-end validation of `testCert`! -/
theorem testContract_cert_valid :
    verifySolAstCert testContract testModel testCert = true := by
  decide +kernel

/-! ## 4. Kernel-Checked Mutant Rejection Tests (pure kernel `decide`) -/

/-- Mutant 1: changing checked `.add` to checked `.sub` in the Solidity AST is rejected. -/
def testContractMutantOp : SolContract :=
  { testContract with
    functions :=
      [{ testAddFnSol with
         body :=
           [ .reqError
               (.binOp .neq (.uintN 128) false (.var "delta" (.uintN 128)) (.lit Word.zero (.uintN 128)))
               "NullAmount" []
           , .storageWrite testRootExprSol (some testPackedBits) (.uintN 128)
               (.binOp .sub (.uintN 128) true testReadSol (.var "delta" (.uintN 128))) ] }] }

theorem mutant_op_rejected :
    verifySolAstCert testContractMutantOp testModel testCert = false := by
  decide +kernel

/-- Mutant 1b: perturbing the ERC-7201 root slot constant by `+ 1` is rejected. -/
def testContractMutantSlot : SolContract :=
  let badRoot := SolExpr.erc7201Root (Word.ofNatModulo (testRootSlotNat + 1)) "verity.test.vault"
  { testContract with
    functions :=
      [{ testAddFnSol with
         body :=
           [ .reqError
               (.binOp .neq (.uintN 128) false (.var "delta" (.uintN 128)) (.lit Word.zero (.uintN 128)))
               "NullAmount" []
           , .storageWrite badRoot (some testPackedBits) (.uintN 128) testAddExprSol ] }] }

theorem mutant_slot_rejected :
    verifySolAstCert testContractMutantSlot testModel testCert = false := by
  decide +kernel

/-- Mutant 2 (Anti-cheating): replacing the core `storageWrite` certificate with
    `StmtCert.assumedStmt` is rejected even when the trust manifest declares the tag. -/
def cheatTag : AssumedTag :=
  { id := "cheat_storage_write"
    category := .inlineAssembly
    solcNodeId := 999
    status := .assumed }

def testCertMutantAssumed : ContractCert :=
  let cheatBodyCert : StmtCert :=
    .seq
      (.reqErrorDirect (.binOpPure (.var "delta" true) .lit) .nil)
      (.seq
        (.assumedStmt cheatTag .nil [("delta", "delta")]
          [ testAddGuardStmtVer
          , .letVar "__cur" (.storageArrayElement testRawField (.literal testRootSlotNat))
          , .setStorageArrayElement testRawField (.literal testRootSlotNat)
              (packedWriteExprOffsetZero testPackedBits (.localVar "__cur") (.localVar "__sum")) ])
        .nil)
  { testCert with
    fnCerts :=
      [{ testFnCert with
         bodyCert := cheatBodyCert
         assumedTags := [cheatTag] }] }

theorem mutant_assumed_on_core_rejected :
    verifySolAstCert testContract testModel testCertMutantAssumed = false := by
  decide +kernel

/-! ## 5. `require(cond, Err(args))` Evaluation Order (pure kernel `decide`)

`solc 0.8.35` (legacy and via-IR) evaluates `cond`, then the error arguments even when
`cond` holds, then tests. Verity's `if` and `Stmt.requireError` evaluate the arguments
only on failure, so the checker accepts only arguments with an empty Verity prelude. -/

/-- A one-word custom error. -/
def reqArgErrTooSmall : ErrorDef := { name := "TooSmall", params := [.uint256] }

/-- Error argument `delta + delta` (checked `uint128`). -/
def reqArgArgSol : SolExpr :=
  .binOp .add (.uintN 128) true (.var "delta" (.uintN 128)) (.var "delta" (.uintN 128))

/-- Verity prelude computing `delta + delta` with the overflow check. -/
def reqArgArgGuardVer : Stmt :=
  .ite (.lt (.literal (2 ^ 128 - 1)) (.add testDeltaCleanVer testDeltaCleanVer))
    [.panic .arithmeticOverflow]
    [.assignVar "__arg" (.add testDeltaCleanVer testDeltaCleanVer)]

/-- Guard `delta != 0`. -/
def reqArgCondSol : SolExpr :=
  .binOp .neq (.uintN 128) false (.var "delta" (.uintN 128)) (.lit Word.zero (.uintN 128))

/-- Verity guard `delta != 0`. -/
def reqArgCondVer : Expr := .logicalNot (.eq testDeltaCleanVer (.literal 0))

/-- One-statement external `f(uint128 delta)`. -/
def reqArgMkSol (s : SolStmt) : SolContract :=
  { name := "ReqArgs"
    errors := [reqArgErrTooSmall]
    functions :=
      [{ name := "f"
         visibility := .external_
         params := [{ name := "delta", ty := .uintN 128 }]
         body := [s] }] }

/-- Verity model of `f` with the given body (non-payable). -/
def reqArgMkVer (body : List Stmt) : CompilationModel :=
  { name := "ReqArgs"
    fields := [{ name := testRawField, ty := .uint256, slot := some 0 }]
    constructor := none
    errors := [reqArgErrTooSmall]
    functions :=
      [{ name := "f"
         params := [{ name := "delta", ty := .uintN 128 }]
         returnType := none
         isInternal := false
         body := nonpayableGuardStmt :: body ++ [.stop] }] }

/-- Certificate of `f` with the given statement certificate. -/
def reqArgMkCert (b : StmtCert) : ContractCert :=
  { contractName := "ReqArgs"
    solcVersion := "0.8.35"
    fnCerts :=
      [{ fnName := "f"
         rawStorageField := testRawField
         fuel := 16
         hasNonpayableGuard := true
         paramBindings := [("delta", "delta")]
         bodyCert := .seq b .nil
         assumedTags := [] }] }

/-- Certificate of the argument `delta + delta` (checked arithmetic into `__arg`). -/
def reqArgArgCert : ExprCertList :=
  .cons (.binOpCheckedArith (.var "delta" true) (.var "delta" true) "__arg" none) .nil

/-- Positive control: the checked-arithmetic argument certificate is accepted under an
    unconditional `revert TooSmall(delta + delta)`. -/
theorem reqArg_revert_effectful_arg_valid :
    verifySolAstCert (reqArgMkSol (.revertError "TooSmall" [reqArgArgSol]))
      (reqArgMkVer [reqArgArgGuardVer, .revertError "TooSmall" [.localVar "__arg"]])
      (reqArgMkCert (.revertError reqArgArgCert)) = true := by
  decide +kernel

/-- `require(delta != 0, TooSmall(delta + delta))` against a Verity `if` that evaluates the
    checked addition only on failure is rejected (`solc` evaluates it, and may revert
    with `Panic(0x11)`, even when the condition holds). -/
theorem reqArg_effectful_arg_lazy_rejected :
    verifySolAstCert (reqArgMkSol (.reqError reqArgCondSol "TooSmall" [reqArgArgSol]))
      (reqArgMkVer [.ite reqArgCondVer []
        [reqArgArgGuardVer, .revertError "TooSmall" [.localVar "__arg"]]])
      (reqArgMkCert (.reqErrorIte (.binOpPure (.var "delta" true) .lit) reqArgArgCert)) =
        false := by
  decide +kernel

/-- A pure argument against the same lazy Verity `if` is accepted. -/
theorem reqArg_pure_arg_lazy_valid :
    verifySolAstCert
      (reqArgMkSol (.reqError reqArgCondSol "TooSmall" [.var "delta" (.uintN 128)]))
      (reqArgMkVer [.ite reqArgCondVer [] [.revertError "TooSmall" [testDeltaCleanVer]]])
      (reqArgMkCert (.reqErrorIte (.binOpPure (.var "delta" true) .lit)
        (.cons (.var "delta" true) .nil))) = true := by
  decide +kernel

end Compiler.Proofs.SolidityImport.SolAST.Compose
