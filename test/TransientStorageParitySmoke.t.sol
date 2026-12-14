// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// Bundles multiple calls to the compiled Verity contract inside a single EVM
/// transaction so intra-transaction EIP-1153 transient state is observable
/// even when Forge runs each top-level test call in an isolated transaction.
contract TransientTxRunner {
    address internal immutable target;

    constructor(address _target) {
        target = _target;
    }

    function _call(bytes memory callData) internal returns (bytes memory out) {
        bool ok;
        (ok, out) = target.call(callData);
        require(ok, "verity call reverted");
    }

    function runUint256Sequence()
        external
        returns (uint256 afterSet, uint256 setThenTloadVal, uint256 tstoreThenGetVal)
    {
        _call(abi.encodeWithSignature("setFlag(uint256)", uint256(1)));
        afterSet = abi.decode(_call(abi.encodeWithSignature("getFlag()")), (uint256));
        setThenTloadVal = abi.decode(
            _call(abi.encodeWithSignature("setFlagThenTload(uint256)", uint256(7))), (uint256)
        );
        tstoreThenGetVal = abi.decode(
            _call(abi.encodeWithSignature("tstoreThenGetFlag(uint256)", uint256(42))), (uint256)
        );
    }

    function runSameSlotSequence() external returns (uint256 flagBefore, uint256 persistedAfter, uint256 flagAfter) {
        _call(abi.encodeWithSignature("setPersisted(uint256)", uint256(77)));
        flagBefore = abi.decode(_call(abi.encodeWithSignature("getFlag()")), (uint256));
        _call(abi.encodeWithSignature("setFlag(uint256)", uint256(1)));
        persistedAfter = abi.decode(_call(abi.encodeWithSignature("getPersisted()")), (uint256));
        flagAfter = abi.decode(_call(abi.encodeWithSignature("getFlag()")), (uint256));
    }

    function runInt256Sequence() external returns (int256 initial, int256 summed, int256 fromTstore) {
        _call(abi.encodeWithSignature("setDelta(int256)", int256(-5)));
        initial = abi.decode(_call(abi.encodeWithSignature("getDelta()")), (int256));
        summed = abi.decode(_call(abi.encodeWithSignature("addToDelta(int256)", int256(2))), (int256));
        fromTstore = abi.decode(
            _call(abi.encodeWithSignature("tstoreThenGetDelta(uint256)", uint256(int256(-9)))), (int256)
        );
    }

    function runAddressSequence(address pAddr, address tAddr)
        external
        returns (address persistedOut, address transientOut, uint256 tloadOut, address tstoreOut)
    {
        _call(abi.encodeWithSignature("setPersistedOwner(address)", pAddr));
        _call(abi.encodeWithSignature("setActor(address)", tAddr));
        persistedOut = abi.decode(_call(abi.encodeWithSignature("getPersistedOwner()")), (address));
        transientOut = abi.decode(_call(abi.encodeWithSignature("getActor()")), (address));
        tloadOut = abi.decode(
            _call(abi.encodeWithSignature("setActorThenTload(address)", address(0x1234))), (uint256)
        );
        tstoreOut = abi.decode(
            _call(abi.encodeWithSignature("tstoreThenGetActor(uint256)", uint256(0x5678))), (address)
        );
    }

    function runPackedSequence()
        external
        returns (uint256 persistedOut, bool bOut, address aOut, uint8 uOut)
    {
        _call(abi.encodeWithSignature("setPersistedAtPackedSlot(uint256)", uint256(0xdeadbeef)));
        _call(
            abi.encodeWithSignature(
                "setPackedTransient(bool,address,uint8)", true, address(0xabcd), uint8(0x5a)
            )
        );
        persistedOut = abi.decode(_call(abi.encodeWithSignature("getPersistedAtPackedSlot()")), (uint256));
        bOut = abi.decode(_call(abi.encodeWithSignature("getPackedBool()")), (bool));
        aOut = abi.decode(_call(abi.encodeWithSignature("getPackedAddr()")), (address));
        uOut = abi.decode(_call(abi.encodeWithSignature("getPackedSmall()")), (uint8));
    }
}

/// Actual EVM execution check for `TransientStorageExecutableSmoke` (#3156):
/// compiled Yul uses `tstore`/`tload` for transient fields and `sstore`/`sload`
/// for persistent fields, matching the fixed Lean executable model.
contract TransientStorageParitySmokeTest is Test, YulTestBase {
    address internal smoke;
    TransientTxRunner internal runner;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.TransientStorageExecutableSmoke",
            "TransientStorageExecutableSmoke",
            _smokeYulDir()
        );
        runner = new TransientTxRunner(smoke);
    }

    function _call(bytes memory callData) internal returns (bytes memory out) {
        bool ok;
        (ok, out) = smoke.call(callData);
        assertTrue(ok, "verity call reverted");
    }

    function testUnpackedTransientUint256WriteReadAndTloadTstore() public {
        (uint256 afterSet, uint256 setThenTloadVal, uint256 tstoreThenGetVal) = runner.runUint256Sequence();
        assertEq(afterSet, 1);
        assertEq(setThenTloadVal, 7);
        assertEq(tstoreThenGetVal, 42);
        assertEq(uint256(vm.load(smoke, bytes32(uint256(100)))), 0, "persistent slot 100 must stay 0");
    }

    function testSameSlotPersistentAndTransientIsolation() public {
        (uint256 flagBefore, uint256 persistedAfter, uint256 flagAfter) = runner.runSameSlotSequence();
        assertEq(flagBefore, 0);
        assertEq(persistedAfter, 77);
        assertEq(flagAfter, 1);
        assertEq(uint256(vm.load(smoke, bytes32(uint256(100)))), 77);
    }

    function testUnpackedTransientInt256AndSignedArithmetic() public {
        (int256 initial, int256 summed, int256 fromTstore) = runner.runInt256Sequence();
        assertEq(initial, -5);
        assertEq(summed, -3);
        assertEq(fromTstore, -9);
        assertEq(uint256(vm.load(smoke, bytes32(uint256(101)))), 0, "persistent slot 101 must stay 0");
    }

    function testUnpackedTransientAddressAndSameSlotIsolation() public {
        address pAddr = address(0xaaaa);
        address tAddr = address(0xbbbb);
        (address persistedOut, address transientOut, uint256 tloadOut, address tstoreOut) =
            runner.runAddressSequence(pAddr, tAddr);
        assertEq(persistedOut, pAddr);
        assertEq(transientOut, tAddr);
        assertEq(tloadOut, 0x1234);
        assertEq(tstoreOut, address(0x5678));
        assertEq(uint256(vm.load(smoke, bytes32(uint256(102)))), uint160(pAddr));
    }

    function testPackedTransientAlongsidePersistentSameSlot() public {
        (uint256 persistedOut, bool bOut, address aOut, uint8 uOut) = runner.runPackedSequence();
        assertEq(persistedOut, 0xdeadbeef);
        assertTrue(bOut);
        assertEq(aOut, address(0xabcd));
        assertEq(uOut, 0x5a);
        assertEq(uint256(vm.load(smoke, bytes32(uint256(103)))), 0xdeadbeef);
    }
}

/// Cross-transaction EIP-1153 boundary check: `setUp()` writes both persistent
/// and transient slot 100 in one transaction; `test*` runs in the next transaction
/// where persistent storage survives and transient storage resets to 0.
contract TransientTxBoundarySmokeTest is Test, YulTestBase {
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.TransientStorageExecutableSmoke",
            "TransientStorageExecutableSmoke",
            _smokeYulDir()
        );
        TransientTxRunner runner = new TransientTxRunner(smoke);
        (uint256 flagBefore, uint256 persistedAfter, uint256 flagAfter) = runner.runSameSlotSequence();
        assertEq(flagBefore, 0);
        assertEq(persistedAfter, 77);
        assertEq(flagAfter, 1);
    }

    function testTxBoundaryClearsTransientKeepsPersistent() public {
        (bool okP, bytes memory outP) = smoke.call(abi.encodeWithSignature("getPersisted()"));
        assertTrue(okP, "getPersisted reverted");
        assertEq(abi.decode(outP, (uint256)), 77);

        (bool okF, bytes memory outF) = smoke.call(abi.encodeWithSignature("getFlag()"));
        assertTrue(okF, "getFlag reverted");
        assertEq(abi.decode(outF, (uint256)), 0);
    }
}
