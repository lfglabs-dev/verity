// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

interface IVoidAdapter {
    function notify(address account, uint256 amount) external;
    function check(address account, uint256 amount) external view;
    function notifyBytes(uint256 tag, bytes calldata payload) external;
    function checkBytes(uint256 tag, bytes calldata payload) external view;
}

/// Real deployed adapter recording calls on mutable methods and validating static calldata on view
/// methods; optionally returns trailing non-empty returndata that void callers must ignore.
contract RecordingVoidAdapter {
    bytes public lastCalldata;
    uint256 public callCount;
    bytes internal replyBytes;

    bytes32 internal expectedStaticCalldataHash;
    bool internal enforceStaticHash;

    function setReplyBytes(bytes memory reply) external {
        replyBytes = reply;
    }

    function setExpectedStaticCalldata(bytes memory expected) external {
        expectedStaticCalldataHash = keccak256(expected);
        enforceStaticHash = true;
    }

    function clearExpectedStaticCalldata() external {
        enforceStaticHash = false;
    }

    fallback(bytes calldata) external returns (bytes memory) {
        if (msg.sig == IVoidAdapter.check.selector || msg.sig == IVoidAdapter.checkBytes.selector) {
            if (enforceStaticHash && keccak256(msg.data) != expectedStaticCalldataHash) {
                revert("static calldata mismatch");
            }
            return replyBytes;
        }
        lastCalldata = msg.data;
        callCount += 1;
        return replyBytes;
    }
}

/// Deployed adapter that reverts with configurable custom error, Error(string), Panic(uint256),
/// empty revert, or odd-length raw revert bytes.
contract RevertingVoidAdapter {
    error AdapterRejected(address account, uint256 amount);

    uint8 public mode;

    function setMode(uint8 m) external {
        mode = m;
    }

    function _revertWithMode(address account, uint256 amount) internal view {
        if (mode == 0) {
            revert AdapterRejected(account, amount);
        }
        if (mode == 1) {
            revert("adapter rejected call");
        }
        if (mode == 2) {
            uint256 x = type(uint256).max;
            x += 1; // Panic(0x11)
        }
        if (mode == 3) {
            assembly {
                revert(0, 0)
            }
        }
        assembly {
            mstore(0, 0xdeadbeef42000000000000000000000000000000000000000000000000000000)
            revert(0, 5)
        }
    }

    function notify(address account, uint256 amount) external view {
        _revertWithMode(account, amount);
    }

    function check(address account, uint256 amount) external view {
        _revertWithMode(account, amount);
    }

    function notifyBytes(uint256 tag, bytes calldata payload) external view {
        _revertWithMode(address(uint160(tag)), payload.length);
    }

    function checkBytes(uint256 tag, bytes calldata payload) external view {
        _revertWithMode(address(uint160(tag)), payload.length);
    }
}

/// Reference Solidity 0.8 caller exercising the exact same four void typed-interface call shapes.
contract SolidityVoidCaller {
    uint256 public settled;
    uint256 public lastValue;

    function settleAfterNotify(IVoidAdapter adapter, address account, uint256 amount) external {
        adapter.notify(account, amount);
        settled = 1;
        lastValue = amount;
    }

    function settleAfterCheck(IVoidAdapter adapter, address account, uint256 amount) external {
        adapter.check(account, amount);
        settled = 2;
        lastValue = amount;
    }

    function probeCheckView(IVoidAdapter adapter, address account, uint256 amount) external view returns (uint256) {
        adapter.check(account, amount);
        return settled + amount;
    }

    function settleAfterNotifyBytes(IVoidAdapter adapter, uint256 tag, bytes calldata payload) external {
        adapter.notifyBytes(tag, payload);
        settled = 3;
        lastValue = tag;
    }

    function settleAfterCheckBytes(IVoidAdapter adapter, uint256 tag, bytes calldata payload) external {
        adapter.checkBytes(tag, payload);
        settled = 4;
        lastValue = tag;
    }

    function probeCheckBytesView(IVoidAdapter adapter, uint256 tag, bytes calldata payload)
        external
        view
        returns (uint256)
    {
        adapter.checkBytes(tag, payload);
        return settled + tag;
    }
}

/// Regression and fuzz tests for #3015: void typed-interface calls (`noReturnModule` static +
/// non-static, and `abiCallModule` with empty return shape static + non-static) revert with empty
/// data before the call when `extcodesize(target) == 0`, without committing post-call state.
contract VoidCallCodeCheckSmokeTest is Test, YulTestBase {
    address internal smoke;
    RecordingVoidAdapter internal realAdapter;
    RevertingVoidAdapter internal revertingAdapter;
    SolidityVoidCaller internal solidityRef;

    address internal constant ACCOUNT = address(0xA11CE);

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.VoidCallCodeCheckSmoke", "VoidCallCodeCheckSmoke", _smokeYulDir()
        );
        realAdapter = new RecordingVoidAdapter();
        revertingAdapter = new RevertingVoidAdapter();
        solidityRef = new SolidityVoidCaller();
    }

    function _getSettled() internal view returns (uint256) {
        (bool ok, bytes memory out) = smoke.staticcall(abi.encodeWithSignature("getSettled()"));
        require(ok, "getSettled failed");
        return abi.decode(out, (uint256));
    }

    function _getLastValue() internal view returns (uint256) {
        (bool ok, bytes memory out) = smoke.staticcall(abi.encodeWithSignature("getLastValue()"));
        require(ok, "getLastValue failed");
        return abi.decode(out, (uint256));
    }

    function _assertAllVoidPathsRevertEmptyAndKeepState(
        address target,
        address account,
        uint256 amount,
        bytes memory payload,
        string memory label
    ) internal {
        uint256 settledBefore = _getSettled();
        uint256 lastBefore = _getLastValue();

        // 1. Non-static noReturnModule (`CALL`)
        (bool ok1, bytes memory err1) = smoke.call(
            abi.encodeWithSignature("settleAfterNotify(address,address,uint256)", target, account, amount)
        );
        (bool refOk1, bytes memory refErr1) = address(solidityRef).call(
            abi.encodeCall(SolidityVoidCaller.settleAfterNotify, (IVoidAdapter(target), account, amount))
        );
        assertFalse(ok1, string.concat(label, ": settleAfterNotify must revert"));
        assertEq(ok1, refOk1, string.concat(label, ": settleAfterNotify parity"));
        assertEq(err1, refErr1, string.concat(label, ": settleAfterNotify empty revert data"));
        assertEq(err1.length, 0, string.concat(label, ": settleAfterNotify revert length"));
        assertEq(_getSettled(), settledBefore, string.concat(label, ": settled unchanged after notify"));
        assertEq(_getLastValue(), lastBefore, string.concat(label, ": lastValue unchanged after notify"));

        // 2. Static noReturnModule (`STATICCALL`) in state-changing and view callers
        (bool ok2, bytes memory err2) = smoke.call(
            abi.encodeWithSignature("settleAfterCheck(address,address,uint256)", target, account, amount)
        );
        assertFalse(ok2, string.concat(label, ": settleAfterCheck must revert"));
        assertEq(err2.length, 0, string.concat(label, ": settleAfterCheck revert length"));
        assertEq(_getSettled(), settledBefore, string.concat(label, ": settled unchanged after check"));

        (bool ok3, bytes memory err3) = smoke.staticcall(
            abi.encodeWithSignature("probeCheckView(address,address,uint256)", target, account, amount)
        );
        (bool refOk3, bytes memory refErr3) = address(solidityRef).staticcall(
            abi.encodeCall(SolidityVoidCaller.probeCheckView, (IVoidAdapter(target), account, amount))
        );
        assertFalse(ok3, string.concat(label, ": probeCheckView must revert"));
        assertEq(ok3, refOk3, string.concat(label, ": probeCheckView parity"));
        assertEq(err3, refErr3, string.concat(label, ": probeCheckView empty revert data"));

        // 3. Non-static abiCallModule empty-return (`CALL`)
        (bool ok4, bytes memory err4) = smoke.call(
            abi.encodeWithSignature("settleAfterNotifyBytes(address,uint256,bytes)", target, amount, payload)
        );
        (bool refOk4, bytes memory refErr4) = address(solidityRef).call(
            abi.encodeCall(SolidityVoidCaller.settleAfterNotifyBytes, (IVoidAdapter(target), amount, payload))
        );
        assertFalse(ok4, string.concat(label, ": settleAfterNotifyBytes must revert"));
        assertEq(ok4, refOk4, string.concat(label, ": settleAfterNotifyBytes parity"));
        assertEq(err4, refErr4, string.concat(label, ": settleAfterNotifyBytes empty revert data"));
        assertEq(err4.length, 0, string.concat(label, ": settleAfterNotifyBytes revert length"));
        assertEq(_getSettled(), settledBefore, string.concat(label, ": settled unchanged after notifyBytes"));

        // 4. Static abiCallModule empty-return (`STATICCALL`) in state-changing and view callers
        (bool ok5, bytes memory err5) = smoke.call(
            abi.encodeWithSignature("settleAfterCheckBytes(address,uint256,bytes)", target, amount, payload)
        );
        assertFalse(ok5, string.concat(label, ": settleAfterCheckBytes must revert"));
        assertEq(err5.length, 0, string.concat(label, ": settleAfterCheckBytes revert length"));
        assertEq(_getSettled(), settledBefore, string.concat(label, ": settled unchanged after checkBytes"));

        (bool ok6, bytes memory err6) = smoke.staticcall(
            abi.encodeWithSignature("probeCheckBytesView(address,uint256,bytes)", target, amount, payload)
        );
        (bool refOk6, bytes memory refErr6) = address(solidityRef).staticcall(
            abi.encodeCall(SolidityVoidCaller.probeCheckBytesView, (IVoidAdapter(target), amount, payload))
        );
        assertFalse(ok6, string.concat(label, ": probeCheckBytesView must revert"));
        assertEq(ok6, refOk6, string.concat(label, ": probeCheckBytesView parity"));
        assertEq(err6, refErr6, string.concat(label, ": probeCheckBytesView empty revert data"));
    }

    function testEOATargetRevertsEmptyAndDoesNotCommitState() public {
        address eoa = vm.addr(1);
        vm.deal(eoa, 10 ether);
        assertEq(eoa.code.length, 0, "EOA must have no code");
        _assertAllVoidPathsRevertEmptyAndKeepState(eoa, ACCOUNT, 77, hex"01020304", "funded EOA");
    }

    function testUndeployedAddressRevertsEmptyAndDoesNotCommitState() public {
        address undeployed = address(0xDeaD00000000000000000000000000000000BEEf);
        assertEq(undeployed.code.length, 0, "undeployed must have no code");
        _assertAllVoidPathsRevertEmptyAndKeepState(undeployed, ACCOUNT, 99, hex"cafebabe01", "undeployed");
        _assertAllVoidPathsRevertEmptyAndKeepState(address(0), ACCOUNT, 1, "", "zero address");
    }

    function testRealDeployedAdapterReceivesExactPayloadAndCommitsPostCallState() public {
        bytes[3] memory replies = [bytes(""), hex"1234567890", abi.encode(uint256(1), uint256(2))];
        bytes memory payload = hex"0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2021";

        for (uint256 i = 0; i < replies.length; i++) {
            realAdapter.setReplyBytes(replies[i]);
            uint256 amount = 100 + i;

            // 1. Non-static noReturnModule
            (bool ok1,) = smoke.call(
                abi.encodeWithSignature(
                    "settleAfterNotify(address,address,uint256)", address(realAdapter), ACCOUNT, amount
                )
            );
            assertTrue(ok1, "settleAfterNotify failed on real adapter");
            assertEq(realAdapter.lastCalldata(), abi.encodeCall(IVoidAdapter.notify, (ACCOUNT, amount)));
            assertEq(_getSettled(), 1);
            assertEq(_getLastValue(), amount);

            // 2. Static noReturnModule (exact calldata pinned by adapter hash check)
            realAdapter.setExpectedStaticCalldata(abi.encodeCall(IVoidAdapter.check, (ACCOUNT, amount + 10)));
            (bool ok2,) = smoke.call(
                abi.encodeWithSignature(
                    "settleAfterCheck(address,address,uint256)", address(realAdapter), ACCOUNT, amount + 10
                )
            );
            assertTrue(ok2, "settleAfterCheck failed on real adapter");
            assertEq(_getSettled(), 2);
            assertEq(_getLastValue(), amount + 10);

            (bool ok3, bytes memory out3) = smoke.staticcall(
                abi.encodeWithSignature(
                    "probeCheckView(address,address,uint256)", address(realAdapter), ACCOUNT, amount + 10
                )
            );
            assertTrue(ok3, "probeCheckView failed on real adapter");
            assertEq(abi.decode(out3, (uint256)), 2 + amount + 10);

            // 3. Non-static abiCallModule empty-return
            (bool ok4,) = smoke.call(
                abi.encodeWithSignature(
                    "settleAfterNotifyBytes(address,uint256,bytes)", address(realAdapter), amount + 20, payload
                )
            );
            assertTrue(ok4, "settleAfterNotifyBytes failed on real adapter");
            assertEq(
                realAdapter.lastCalldata(), abi.encodeCall(IVoidAdapter.notifyBytes, (amount + 20, payload))
            );
            assertEq(_getSettled(), 3);
            assertEq(_getLastValue(), amount + 20);

            // 4. Static abiCallModule empty-return
            realAdapter.setExpectedStaticCalldata(abi.encodeCall(IVoidAdapter.checkBytes, (amount + 30, payload)));
            (bool ok5,) = smoke.call(
                abi.encodeWithSignature(
                    "settleAfterCheckBytes(address,uint256,bytes)", address(realAdapter), amount + 30, payload
                )
            );
            assertTrue(ok5, "settleAfterCheckBytes failed on real adapter");
            assertEq(_getSettled(), 4);
            assertEq(_getLastValue(), amount + 30);

            (bool ok6, bytes memory out6) = smoke.staticcall(
                abi.encodeWithSignature(
                    "probeCheckBytesView(address,uint256,bytes)", address(realAdapter), amount + 30, payload
                )
            );
            assertTrue(ok6, "probeCheckBytesView failed on real adapter");
            assertEq(abi.decode(out6, (uint256)), 4 + amount + 30);
        }
    }

    function testRevertingAdapterBubblesExactRevertPayloadAndRollsBackState() public {
        bytes memory payload = hex"aa55ff";
        for (uint8 mode = 0; mode < 5; mode++) {
            revertingAdapter.setMode(mode);

            (, bytes memory expectedNotify) =
                address(revertingAdapter).staticcall(abi.encodeCall(IVoidAdapter.notify, (ACCOUNT, 55)));
            (bool ok1, bytes memory err1) = smoke.call(
                abi.encodeWithSignature(
                    "settleAfterNotify(address,address,uint256)", address(revertingAdapter), ACCOUNT, uint256(55)
                )
            );
            assertFalse(ok1, "settleAfterNotify must revert");
            assertEq(err1, expectedNotify, "notify revert payload must bubble");
            assertEq(_getSettled(), 0, "settled must stay 0");

            (bool ok2, bytes memory err2) = smoke.staticcall(
                abi.encodeWithSignature(
                    "probeCheckView(address,address,uint256)", address(revertingAdapter), ACCOUNT, uint256(55)
                )
            );
            assertFalse(ok2, "probeCheckView must revert");
            assertEq(err2, expectedNotify, "check revert payload must bubble");

            (, bytes memory expectedBytes) =
                address(revertingAdapter).staticcall(abi.encodeCall(IVoidAdapter.notifyBytes, (77, payload)));
            (bool ok3, bytes memory err3) = smoke.call(
                abi.encodeWithSignature(
                    "settleAfterNotifyBytes(address,uint256,bytes)",
                    address(revertingAdapter),
                    uint256(77),
                    payload
                )
            );
            assertFalse(ok3, "settleAfterNotifyBytes must revert");
            assertEq(err3, expectedBytes, "notifyBytes revert payload must bubble");
            assertEq(_getSettled(), 0, "settled must stay 0");

            (bool ok4, bytes memory err4) = smoke.staticcall(
                abi.encodeWithSignature(
                    "probeCheckBytesView(address,uint256,bytes)",
                    address(revertingAdapter),
                    uint256(77),
                    payload
                )
            );
            assertFalse(ok4, "probeCheckBytesView must revert");
            assertEq(err4, expectedBytes, "checkBytes revert payload must bubble");
        }
    }

    function testFuzz_CodeLessTargetRevertsEmptyAndMatchesSolidity(
        address target,
        address account,
        uint96 amount,
        bytes calldata payload
    ) public {
        vm.assume(target.code.length == 0);
        vm.assume(payload.length <= 256);
        _assertAllVoidPathsRevertEmptyAndKeepState(target, account, uint256(amount), payload, "fuzzed codeless");
    }

    function testFuzz_DeployedTargetSucceedsWithExactCalldata(
        uint160 rawTarget,
        address account,
        uint96 amount,
        bytes calldata payload
    ) public {
        vm.assume(payload.length <= 256);
        address target = address(rawTarget);
        vm.assume(
            target != address(0) && uint160(target) > 0x100 && target != address(vm) && target != smoke
                && target != address(realAdapter) && target != address(revertingAdapter)
                && target != address(solidityRef) && target != address(this)
        );

        vm.etch(target, address(realAdapter).code);
        RecordingVoidAdapter etched = RecordingVoidAdapter(target);

        (bool ok1,) = smoke.call(
            abi.encodeWithSignature(
                "settleAfterNotify(address,address,uint256)", target, account, uint256(amount)
            )
        );
        assertTrue(ok1, "fuzzed notify failed");
        assertEq(etched.lastCalldata(), abi.encodeCall(IVoidAdapter.notify, (account, uint256(amount))));
        assertEq(_getSettled(), 1);
        assertEq(_getLastValue(), uint256(amount));

        etched.setExpectedStaticCalldata(abi.encodeCall(IVoidAdapter.check, (account, uint256(amount))));
        (bool ok2, bytes memory out2) = smoke.staticcall(
            abi.encodeWithSignature(
                "probeCheckView(address,address,uint256)", target, account, uint256(amount)
            )
        );
        assertTrue(ok2, "fuzzed probeCheckView failed");
        assertEq(abi.decode(out2, (uint256)), 1 + uint256(amount));

        (bool ok3,) = smoke.call(
            abi.encodeWithSignature(
                "settleAfterNotifyBytes(address,uint256,bytes)", target, uint256(amount), payload
            )
        );
        assertTrue(ok3, "fuzzed notifyBytes failed");
        assertEq(etched.lastCalldata(), abi.encodeCall(IVoidAdapter.notifyBytes, (uint256(amount), payload)));
        assertEq(_getSettled(), 3);

        etched.setExpectedStaticCalldata(abi.encodeCall(IVoidAdapter.checkBytes, (uint256(amount), payload)));
        (bool ok4, bytes memory out4) = smoke.staticcall(
            abi.encodeWithSignature(
                "probeCheckBytesView(address,uint256,bytes)", target, uint256(amount), payload
            )
        );
        assertTrue(ok4, "fuzzed probeCheckBytesView failed");
        assertEq(abi.decode(out4, (uint256)), 3 + uint256(amount));
    }
}
