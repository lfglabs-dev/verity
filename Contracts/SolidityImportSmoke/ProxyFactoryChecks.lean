import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

namespace SolidityImportSmoke.ProxyFactoryChecks

open Compiler.CompilationModel Denote ByteExternalCall
open Compiler.CompilationModel.SolidityImport

solidity_profile factoryOsaka where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile factoryOsakaLegacy where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "ProxyFactorySequence.sol"
  using factoryOsaka
  contract ProxyFactorySequence
  function setAuthority(address)
  function authority()
  function createProxy(«ITokenTarget.TokenConfig»,bytes32)
  function predictProxy(«ITokenTarget.TokenConfig»,bytes32)
  function isDeployed(address)
  function deployedCount()
  function encodeInitCallMemory(address,«ITokenTarget.TokenConfig»)
  function predictBetweenEncodes(address,«ITokenTarget.TokenConfig»,bytes32,uint256)
  function encodeComplexCall(uint8,address,«ITokenTarget.ComplexSchedule»,bytes)

#guard imported.report.functions.length == 9
#guard imported.report.functions.all (·.denoteCovered)

-- `createProxy` uses `SolidityCreate2Dynamic`: it must carry `reentrancyAdversarial`,
-- `allowPostInteractionWrites`, and `solidity_post_call_state_access`, NEVER `reentrancyTrusted`.
#guard
  match imported.model.functions.find? (·.name == "createProxy") with
  | some fn =>
      fn.reentrancyAdversarial && fn.allowPostInteractionWrites && !fn.reentrancyTrusted &&
        fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

-- `predictProxy` is a pure/view entry point with no reentrancy window.
#guard
  match imported.model.functions.find? (·.name == "predictProxy") with
  | some fn =>
      fn.isView && !fn.reentrancyAdversarial && !fn.reentrancyTrusted
  | none => false

/-! State-count invariance (`OneSlot` vs `TwoSlots`) across legacy and via-IR pipelines. -/

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "ProxyFactoryOneSlot.sol"
  using factoryOsakaLegacy
  contract ProxyFactoryOneSlot
  function predictProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function createProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function deployOnly(address,«ITokenTarget.TokenConfig»,bytes32)
  function encodeMemoryConfig(address,«ITokenTarget.TokenConfig»)
  function encodeComplexCall(address,«ITokenTarget.ComplexSchedule»,bytes)
  function encodeStaticEnumBesideString(«ITokenTarget.ScheduleMode»,uint256,string)

solidity_import twoLegacy from "Contracts/SolidityImportSmoke" entry "ProxyFactoryTwoSlots.sol"
  using factoryOsakaLegacy
  contract ProxyFactoryTwoSlots
  function predictProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function createProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function deployOnly(address,«ITokenTarget.TokenConfig»,bytes32)
  function encodeMemoryConfig(address,«ITokenTarget.TokenConfig»)
  function encodeComplexCall(address,«ITokenTarget.ComplexSchedule»,bytes)
  function encodeStaticEnumBesideString(«ITokenTarget.ScheduleMode»,uint256,string)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "ProxyFactoryOneSlot.sol"
  using factoryOsaka
  contract ProxyFactoryOneSlot
  function predictProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function createProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function deployOnly(address,«ITokenTarget.TokenConfig»,bytes32)
  function encodeMemoryConfig(address,«ITokenTarget.TokenConfig»)
  function encodeComplexCall(address,«ITokenTarget.ComplexSchedule»,bytes)
  function encodeStaticEnumBesideString(«ITokenTarget.ScheduleMode»,uint256,string)

solidity_import twoIr from "Contracts/SolidityImportSmoke" entry "ProxyFactoryTwoSlots.sol"
  using factoryOsaka
  contract ProxyFactoryTwoSlots
  function predictProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function createProxy(address,«ITokenTarget.TokenConfig»,bytes32)
  function deployOnly(address,«ITokenTarget.TokenConfig»,bytes32)
  function encodeMemoryConfig(address,«ITokenTarget.TokenConfig»)
  function encodeComplexCall(address,«ITokenTarget.ComplexSchedule»,bytes)
  function encodeStaticEnumBesideString(«ITokenTarget.ScheduleMode»,uint256,string)

private def bodyRepr (m : CompilationModel) (name : String) : String :=
  match m.functions.find? (·.name == name) with
  | some f => (repr f.body).pretty 100000
  | none => ""

private def sameBody (one two : CompilationModel) (name : String) : Bool :=
  bodyRepr one name != "" && bodyRepr one name == bodyRepr two name

#guard sameBody oneLegacy.model twoLegacy.model "predictProxy"
#guard sameBody oneLegacy.model twoLegacy.model "createProxy"
#guard sameBody oneLegacy.model twoLegacy.model "deployOnly"
#guard sameBody oneLegacy.model twoLegacy.model "encodeMemoryConfig"
#guard sameBody oneLegacy.model twoLegacy.model "encodeComplexCall"
#guard sameBody oneLegacy.model twoLegacy.model "encodeStaticEnumBesideString"
#guard sameBody oneIr.model twoIr.model "predictProxy"
#guard sameBody oneIr.model twoIr.model "createProxy"
#guard sameBody oneIr.model twoIr.model "deployOnly"
#guard sameBody oneIr.model twoIr.model "encodeMemoryConfig"
#guard sameBody oneIr.model twoIr.model "encodeComplexCall"
#guard sameBody oneIr.model twoIr.model "encodeStaticEnumBesideString"

-- Even without post-CREATE2 writes (`deployOnly` trailing `Create2Helper.deploy(...)`), a root with
-- `SolidityCreate2Dynamic` is never `reentrancyTrusted`.
#guard
  match oneIr.model.functions.find? (·.name == "deployOnly") with
  | some fn => fn.reentrancyAdversarial && !fn.reentrancyTrusted
  | none => false

-- Transport barrier classifier checks: `SolidityCreate2Dynamic` after a low-level `CALL` or
-- conditional `CALL` is NEVER admitted into `onlyTrailingCallReentrancyWindows` (`reentrancyTrusted`),
-- nor into `onlySelfDelegatePostCheckWindows`, while `onlyClosedCallStateWindows` admits it under
-- `reentrancyAdversarial`.
#guard
  let callStmt := Stmt.ecm (Compiler.ECM.YulMemoryCall.module false "ok")
    [.literal 0x2222, .literal 0, .literal 0, .literal 0, .literal 0]
  let selfDelStmt := Stmt.ecm (Compiler.ECM.YulMemoryDelegateCall.module "dok")
    [.contractAddress, .literal 0, .literal 4, .literal 0, .literal 0]
  let c2Stmt := Stmt.ecm (Compiler.ECM.SolidityCreate2Dynamic.module "dep")
    [.literal 0, .literal 0, .literal 4, .literal 1]
  !onlyTrailingCallReentrancyWindows [callStmt, c2Stmt] &&
    !onlyTrailingCallReentrancyWindows [.ite (.literal 1) [callStmt] [], c2Stmt] &&
    !onlySelfDelegatePostCheckWindows [selfDelStmt, c2Stmt] [] &&
    onlyClosedCallStateWindows [callStmt, c2Stmt]

-- Enum-bearing static struct (`StaticEnumMeta { ScheduleMode mode; uint256 cap; }`) passed beside
-- a dynamic `string` to `abi.encodeCall` encodes inline in the static head (`[2, 0x4d, 0x60, ...]`),
-- matching `solc` (`keccak256(cast calldata "configureStaticEnum((uint8,uint256),string)" "(2,77)" "hi")`).
#guard
  let args : List Nat :=
    [2, 0x4d, 0x60, 2, 0x6869000000000000000000000000000000000000000000000000000000000000]
  let tx : DenoteTransaction :=
    { sender := 0x1000, thisAddress := 0x2000, functionSelector := 0, args := args }
  let expected := 0xf6c44c085fcf17e0ca67bf5dbd2dafd75610939c0b698e4f053e468fd88655ca
  match oneIr.model.functions.find? (·.name == "encodeStaticEnumBesideString"),
      oneLegacy.model.functions.find? (·.name == "encodeStaticEnumBesideString") with
  | some fnIr, some fnLeg =>
      let resIr := denoteFunction Differential.oracle oneIr.model fnIr tx Verity.defaultState
      let resLeg := denoteFunction Differential.oracle oneLegacy.model fnLeg tx Verity.defaultState
      resIr.success && resIr.returnWords == [expected] &&
        resLeg.success && resLeg.returnWords == [expected]
  | _, _ => false

/-! Direct Denote unit checks for `executeByteCreate2Dynamic`:
* Deterministic EIP-1014 target address, runtime code installation, and `rawReturndata = []`.
* Duplicate `(salt, initcode)` deployment collides (`collidesOsaka`), returning `0` with `[]`.
* Constructor `REVERT` rolls back child state and preserves revert bytes in `rawReturndata`.
* EIP-3541 (`0xef` prefix) and EIP-3860 (`size > 49152`) enforcement. -/

private def testCreator : Verity.Core.Address := Verity.Core.Address.ofNat 0x1111
private def testSalt : Nat := 0x42
private def testInitBytes : List DenoteMemory.Byte :=
  [⟨0x60, by decide⟩, ⟨0x01, by decide⟩, ⟨0x60, by decide⟩, ⟨0x00, by decide⟩]

private def testMem : DenoteMemory.Memory :=
  (DenoteMemory.Memory.empty.expand 32).copyFrom
    (fun i => testInitBytes.getD i ⟨0, by decide⟩) 0 0 testInitBytes.length

private def baseWorld : Verity.ContractState :=
  let w := { Verity.defaultState with
    thisAddress := testCreator
    byteMemory := testMem }
  w.writeAccount testCreator { nonce := ⟨1, by decide⟩, balance := 0, code := [] }

private def mkAdversary (resp : Request → Verity.ContractState →
    Response Verity.ContractState Verity.StorageKey)
    (hStatic : ∀ r w, r.kind = .staticcall → (resp r w).valid r w) :
    Adversary Verity.ContractState Verity.StorageKey :=
  { respond := resp
    valid := by
      intro r w
      by_cases hs : r.kind = .staticcall
      · exact hStatic r w hs
      · cases resp r w <;> simp [Response.valid, hs] }

private def okAdversary : Adversary Verity.ContractState Verity.StorageKey :=
  mkAdversary
    (fun r w =>
      if r.kind == .create2 then .success w [0x60, 0x00, 0xf3] []
      else .revert [] [])
    (by intro r w hs; simp [hs, show (Kind.staticcall == Kind.create2) = false from rfl, Response.valid])

private def revAdversary : Adversary Verity.ContractState Verity.StorageKey :=
  mkAdversary
    (fun r _w =>
      if r.kind == .create2 then .revert [0xde, 0xad, 0xbe, 0xef] []
      else .revert [] [])
    (by intro r w hs; simp [hs, show (Kind.staticcall == Kind.create2) = false from rfl, Response.valid])

private def efPrefixAdversary : Adversary Verity.ContractState Verity.StorageKey :=
  mkAdversary
    (fun r w =>
      if r.kind == .create2 then .success w [0xef, 0x01] []
      else .revert [] [])
    (by intro r w hs; simp [hs, show (Kind.staticcall == Kind.create2) = false from rfl, Response.valid])

private def mkDenoteState (w : Verity.ContractState)
    (adv : Adversary Verity.ContractState Verity.StorageKey) : DenoteState :=
  { world := w
    bindings := []
    errors := []
    byteCallAdversary := some adv
    byteCallGas := some 1000000 }

private def c2Args : List Expr :=
  [.literal 0, .literal 0, .literal testInitBytes.length, .literal testSalt]

private def expectedTarget : Verity.Core.Address :=
  DenoteCreate2.derivedAddress (oracleByteHash Differential.oracle) testCreator
    (.ofNat testSalt) testInitBytes

-- 1. Successful deployment binds `expectedTarget`, installs runtime code, increments creator nonce,
--    clears `rawReturndata` to `[]`, and causes a second deployment with the same salt/code to
--    collide (`addr == 0`, `rawReturndata == some []`).
#guard
  let mod := Compiler.ECM.SolidityCreate2Dynamic.module "deployed"
  match executeByteCreate2Dynamic Differential.oracle [] (mkDenoteState baseWorld okAdversary)
      mod "deployed" c2Args with
  | .ok (.continue st1, _) =>
      let addr1 := lookupValue st1.bindings "deployed"
      let acct1 := st1.world.accountWorld expectedTarget
      let creator1 := st1.world.accountWorld testCreator
      let ok1 :=
        addr1 == expectedTarget.val &&
        acct1.nonce.val == 1 &&
        acct1.code.length == 3 &&
        creator1.nonce.val == 2 &&
        st1.world.rawReturndata == some []
      match executeByteCreate2Dynamic Differential.oracle []
          (mkDenoteState st1.world okAdversary) mod "deployed" c2Args with
      | .ok (.continue st2, _) =>
          ok1 &&
          lookupValue st2.bindings "deployed" == 0 &&
          (st2.world.accountWorld testCreator).nonce.val == 3 &&
          st2.world.rawReturndata == some []
      | _ => false
  | _ => false

-- 2. Constructor `REVERT` binds `0` and preserves exact revert payload in `rawReturndata`.
#guard
  let mod := Compiler.ECM.SolidityCreate2Dynamic.module "deployed"
  match executeByteCreate2Dynamic Differential.oracle [] (mkDenoteState baseWorld revAdversary)
      mod "deployed" c2Args with
  | .ok (.continue st, _) =>
      lookupValue st.bindings "deployed" == 0 &&
      (st.world.accountWorld expectedTarget).code.isEmpty &&
      st.world.rawReturndata == some [0xde, 0xad, 0xbe, 0xef]
  | _ => false

-- 3. EIP-3541 (`0xef` runtime prefix) fails creation cleanly (`0`, `rawReturndata = []`).
#guard
  let mod := Compiler.ECM.SolidityCreate2Dynamic.module "deployed"
  match executeByteCreate2Dynamic Differential.oracle [] (mkDenoteState baseWorld efPrefixAdversary)
      mod "deployed" c2Args with
  | .ok (.continue st, _) =>
      lookupValue st.bindings "deployed" == 0 &&
      (st.world.accountWorld expectedTarget).code.isEmpty &&
      st.world.rawReturndata == some []
  | _ => false

-- 4. EIP-3860 (`size > 49152`) halts the frame with empty revert data.
#guard
  let mod := Compiler.ECM.SolidityCreate2Dynamic.module "deployed"
  let overArgs : List Expr := [.literal 0, .literal 0, .literal 49153, .literal testSalt]
  match executeByteCreate2Dynamic Differential.oracle [] (mkDenoteState baseWorld okAdversary)
      mod "deployed" overArgs with
  | .ok (.revertWithData [], _) => true
  | _ => false

-- 5. Osaka creation wipes pre-existing foreign persistent `.contractSlot` / `.scoped` storage at
--    `expectedTarget` before running the constructor (without touching unrelated contracts), and
--    preserves `selfBalance` and `codeSize` on `testCreator` across both creation and revert.
#guard
  let mod := Compiler.ECM.SolidityCreate2Dynamic.module "deployed"
  let staleWorld : Verity.ContractState :=
    { baseWorld.withStorageWords (fun k =>
        if k == .contractSlot expectedTarget.val 5 ||
            k == .scoped expectedTarget.val (.addr 2) ||
            k == .contractSlot 0x9999 5 then 42
        else 0) with
      selfBalance := 777
      codeSize := fun raw => if Verity.Core.Address.ofNat raw == testCreator then 99 else 0 }
  let checkCleanTargetAdv : Adversary Verity.ContractState Verity.StorageKey :=
    mkAdversary
      (fun r w =>
        if r.kind == .create2 &&
            w.storageWords (.contractSlot expectedTarget.val 5) == 0 &&
            w.storageWords (.scoped expectedTarget.val (.addr 2)) == 0 &&
            w.storageWords (.contractSlot 0x9999 5) == 42 then
          .success w [0x60, 0x00, 0xf3] []
        else .revert [] [])
      (by intro r w hs; simp [hs, show (Kind.staticcall == Kind.create2) = false from rfl, Response.valid])
  let okRev :=
    match executeByteCreate2Dynamic Differential.oracle [] (mkDenoteState staleWorld revAdversary)
        mod "deployed" c2Args with
    | .ok (.continue stRev, _) =>
        lookupValue stRev.bindings "deployed" == 0 &&
        stRev.world.selfBalance == 777 &&
        stRev.world.codeSize testCreator.val == 99 &&
        stRev.world.storageWords (.contractSlot expectedTarget.val 5) == 42
    | _ => false
  let okCreate :=
    match executeByteCreate2Dynamic Differential.oracle [] (mkDenoteState staleWorld checkCleanTargetAdv)
        mod "deployed" c2Args with
    | .ok (.continue stOk, _) =>
        lookupValue stOk.bindings "deployed" == expectedTarget.val &&
        stOk.world.selfBalance == 777 &&
        stOk.world.codeSize testCreator.val == 99 &&
        stOk.world.codeSize expectedTarget.val == 3 &&
        stOk.world.storageWords (.contractSlot expectedTarget.val 5) == 0 &&
        stOk.world.storageWords (.scoped expectedTarget.val (.addr 2)) == 0 &&
        stOk.world.storageWords (.contractSlot 0x9999 5) == 42
    | _ => false
  okRev && okCreate

-- 6. `clobberedCreate2Sites` bridges `bytesStructStoredSites` <-> `bytesStructLoadedPtrs` across
--    both `box.data[i] = ...` (`hasStructBytesElemWrite`) and `alias = box.data; mcopy(alias, ...)`
--    without flagging unrelated `bytes`-struct stores.
#guard
  let c2Site : Create2TemplateSite :=
    { rootPtrVar := "param_ptr", node := Lean.Json.null, file := "", stack := [] }
  let stmts : List Stmt :=
    [ .letVar "param_ptr" (.localVar "code_ptr")
    , .letVar "alias_ptr" (.add (.localVar "loaded_hdr") (.literal 32)) ]
  let mcopyOnAlias : McopySite :=
    { lenVar := "len", dstPtrVar := "alias_ptr", dstOffVars := [], dstLitOff := 0,
      dstSizeVar := "dsz", srcPtrVar := "src", srcOffVars := [], srcLitOff := 0,
      srcSizeVar := "ssz", node := Lean.Json.null, file := "", stack := [] }
  let hitElemWrite :=
    (clobberedCreate2Sites stmts #[c2Site] #[] #[]
      #[.sub (.localVar "code_ptr") (.literal 32)] #[] true).size == 1
  let hitAliasMcopy :=
    (clobberedCreate2Sites stmts #[c2Site] #[mcopyOnAlias] #[]
      #[.sub (.localVar "code_ptr") (.literal 32)] #["loaded_hdr"] false).size == 1
  let cleanUnrelated :=
    (clobberedCreate2Sites stmts #[c2Site] #[] #[]
      #[.sub (.localVar "other_ptr") (.literal 32)] #["loaded_hdr"] true).isEmpty
  hitElemWrite && hitAliasMcopy && cleanUnrelated

end SolidityImportSmoke.ProxyFactoryChecks
