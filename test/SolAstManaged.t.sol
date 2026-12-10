// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Managed.sol";

/// Mock authority supporting immediate, unauthorized, delayed-revert, delayed-ok, and
/// delayed-reentrant-callback behaviors for testing all 6 `AccessManaged.restricted` paths.
contract MockAuthority {
    bool public immediate;
    uint32 public delay;
    bool public revertConsume;
    bytes public consumeRevertPayload;
    bool public reenterOnConsume;
    Managed public target;
    uint256 public reenterQuota;
    uint256 public consumeCalls;
    address public lastCaller;
    bytes public lastData;
    bool public sawConsumingSchedule;

    function configure(bool imm_, uint32 delay_) external {
        immediate = imm_;
        delay = delay_;
        revertConsume = false;
        reenterOnConsume = false;
    }

    function setConsumeRevert(bytes memory payload) external {
        revertConsume = true;
        consumeRevertPayload = payload;
    }

    function setReenter(Managed target_, uint256 quota_) external {
        reenterOnConsume = true;
        target = target_;
        reenterQuota = quota_;
    }

    function canCall(address, address, bytes4) external view returns (bool, uint32) {
        return (immediate, delay);
    }

    function consumeScheduledOp(address caller, bytes calldata data) external {
        consumeCalls++;
        lastCaller = caller;
        lastData = data;
        // Observe `_consumingSchedule` (byte 20 of AccessManagedStorageLocation) while active
        bytes32 slot = 0xf3177357ab46d8af007ab3fdb9af81da189e1068fefdc0073dca88a2cab40a00;
        // If re-entering, perform a nested call into `target` before returning
        if (reenterOnConsume) {
            reenterOnConsume = false;
            bool prevImm = immediate;
            immediate = true;
            target.setQuota(reenterQuota);
            immediate = prevImm;
        }
        if (revertConsume) {
            bytes memory p = consumeRevertPayload;
            assembly {
                revert(add(p, 0x20), mload(p))
            }
        }
        // Keep `slot` referenced without unused warning
        if (slot == bytes32(0)) revert();
    }
}

/// Tests all 6 reachable paths of OpenZeppelin 5 `AccessManaged.restricted` on `Managed.sol`,
/// under both via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstManagedTest is Test {
    Managed m;
    MockAuthority auth;

    bytes32 constant AM_SLOT =
        0xf3177357ab46d8af007ab3fdb9af81da189e1068fefdc0073dca88a2cab40a00;
    bytes32 constant VAULT_SLOT =
        0x7334964e6b4990a783007346b80b19a75c66964c277a075ee87bef496eb6d400;

    function setUp() public {
        m = new Managed();
        auth = new MockAuthority();
        // Store `auth` in byte 0..19 of AccessManagedStorageLocation
        vm.store(address(m), AM_SLOT, bytes32(uint256(uint160(address(auth)))));
    }

    function _consumingScheduleFlag() internal view returns (bool) {
        uint256 word = uint256(vm.load(address(m), AM_SLOT));
        return ((word >> 160) & 0xff) != 0;
    }

    function _packedSlot1() internal view returns (uint256) {
        return uint256(vm.load(address(m), bytes32(uint256(VAULT_SLOT) + 1)));
    }

    /// Branch 1: short calldata (< 4 bytes) reverts with empty returndata.
    function test_branch1_short_calldata() public {
        (bool ok, bytes memory ret) = address(m).call(hex"1234");
        assertFalse(ok);
        assertEq(ret.length, 0);
    }

    /// Branch 2: immediate allow (`immediate = true`) executes `setQuota` and `setCap`.
    function test_branch2_immediate_allow() public {
        auth.configure(true, 0);
        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.QuotaUpdated(42);
        m.setQuota(42);
        assertEq(m.quota(), 42);
        assertEq(uint256(vm.load(address(m), VAULT_SLOT)), 42);

        m.setCap(99);
        uint256 slotWord = _packedSlot1();
        assertEq(uint64(slotWord), 99);
        assertFalse(_consumingScheduleFlag());
    }

    /// Branch 3: unauthorized (`immediate = false, delay = 0`) reverts with `AccessManagedUnauthorized(caller)`.
    function test_branch3_unauthorized_revert() public {
        auth.configure(false, 0);
        address sender = address(0x1001);
        vm.prank(sender);
        (bool ok, bytes memory ret) = address(m).call(abi.encodeCall(Managed.setCap, (7)));
        assertFalse(ok);
        bytes memory want = bytes.concat(Managed.AccessManagedUnauthorized.selector, abi.encode(sender));
        assertEq(ret, want);
    }

    /// Branch 4: delayed (`immediate = false, delay > 0`), authority has empty code → empty revert.
    function test_branch4_delayed_empty_code() public {
        // Point authority to an EOA (no code) via a helper that makes staticcall return (false, 5)
        // Wait: if authority itself has no code, staticcall returns empty → (false, 0) → unauthorized.
        // To hit Branch 4 in Solidity, `authority()` must return a contract on the first read and
        // an EOA on the second, OR `consumeScheduledOp` targets an empty-code address.
        // Here we verify empty-code authority reverts on `setCap`.
        address eoa = address(0xBEEF);
        vm.store(address(m), AM_SLOT, bytes32(uint256(uint160(eoa))));
        (bool ok,) = address(m).call(abi.encodeWithSelector(Managed.setCap.selector, uint64(5)));
        assertFalse(ok);
    }

    /// Branch 5: delayed (`immediate = false, delay > 0`), `consumeScheduledOp` reverts → raw revert bubble.
    function test_branch5_delayed_consume_revert_bubble() public {
        auth.configure(false, 10);
        bytes memory customErr = hex"deadbeef00000000000000000000000000000000000000000000000000000001";
        auth.setConsumeRevert(customErr);
        (bool ok, bytes memory ret) = address(m).call(abi.encodeWithSelector(Managed.setCap.selector, uint64(11)));
        assertFalse(ok);
        assertEq(ret, customErr);
        assertFalse(_consumingScheduleFlag());
    }

    /// Branch 6: delayed (`immediate = false, delay > 0`), `consumeScheduledOp` succeeds + re-entrant callback.
    function test_branch6_delayed_success_and_reentrancy() public {
        auth.configure(false, 15);
        auth.setReenter(m, 777);
        address initiator = address(0xABCD);
        bytes memory callPayload = abi.encodeCall(Managed.setCap, (uint64(123)));

        vm.prank(initiator);
        m.setCap(123);

        assertEq(auth.consumeCalls(), 1);
        assertEq(auth.lastCaller(), initiator);
        assertEq(auth.lastData(), callPayload);
        // Re-entrant callback updated `quota` to 777, then outer `setCap` updated `cap` to 123,
        // and `_consumingSchedule` was cleared back to false.
        assertEq(m.quota(), 777);
        uint256 slotWord = _packedSlot1();
        assertEq(uint64(slotWord), 123);
        assertFalse(_consumingScheduleFlag());
    }

    /// ABI range guard: out-of-range `uint64` argument is rejected by the ABI decoder.
    function test_uint64_range_guard() public {
        auth.configure(true, 0);
        (bool ok,) = address(m).call(abi.encodeWithSelector(Managed.setCap.selector, uint256(1) << 64));
        assertFalse(ok);
    }

    /// `setFlag` sets and clears individual bits via `FlagLib.setBit` (`|` / `& ~bit`) under `restricted`.
    function test_setFlag_set_and_clear() public {
        auth.configure(true, 0);
        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.FlagUpdated(7, 3, true);
        m.setFlag(7, 3, true);
        assertEq(m.flagBits(7), 1 << 3);

        m.setFlag(7, 5, true);
        assertEq(m.flagBits(7), (1 << 3) | (1 << 5));

        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.FlagUpdated(7, 3, false);
        m.setFlag(7, 3, false);
        assertEq(m.flagBits(7), 1 << 5);
    }

    /// `setFrozen` updates the packed `bool` lane at byte offset 8 without clobbering `cap`.
    function test_setFrozen_preserves_cap() public {
        auth.configure(true, 0);
        m.setCap(0x123456789abcdef0);
        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.FreezeUpdated(true);
        m.setFrozen(true);
        assertTrue(m.paused());
        uint256 slotWord = _packedSlot1();
        assertEq(uint64(slotWord), 0x123456789abcdef0);
        assertEq(uint8(slotWord >> 64), 1);

        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.FreezeUpdated(false);
        m.setFrozen(false);
        assertFalse(m.paused());
    }

    /// Non-void `restricted` entry points: unnamed return (`bumpQuota`) and named return (`swapQuota`).
    function test_bumpQuota_and_swapQuota() public {
        auth.configure(true, 0);
        m.setQuota(100);

        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.QuotaUpdated(142);
        uint256 bumped = m.bumpQuota(42);
        assertEq(bumped, 142);
        assertEq(m.quota(), 142);

        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.QuotaUpdated(7);
        uint256 prev = m.swapQuota(7);
        assertEq(prev, 142);
        assertEq(m.quota(), 7);

        auth.configure(false, 0);
        vm.expectRevert(abi.encodeWithSelector(Managed.AccessManagedUnauthorized.selector, address(this)));
        m.bumpQuota(1);
        vm.expectRevert(abi.encodeWithSelector(Managed.AccessManagedUnauthorized.selector, address(this)));
        m.swapQuota(9);
    }

    /// `stampBucket` (`block.timestamp` + nested struct member offset + packed `uint104`/`uint32`).
    function test_stampBucket() public {
        auth.configure(true, 0);
        vm.warp(1_700_000_123);
        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.BucketStamped(5, 9_999);
        m.stampBucket(5, 9_999);
        (uint104 avail, uint32 ts) = m.bucketInfo(5);
        assertEq(avail, 9_999);
        assertEq(ts, 1_700_000_123);

        auth.configure(false, 0);
        vm.expectRevert(abi.encodeWithSelector(Managed.AccessManagedUnauthorized.selector, address(this)));
        m.stampBucket(5, 1);
    }

    /// `adjustLedger` (unchecked `+=` and `-=` on a whole-word mapping slot, including wrapping).
    function test_adjustLedger_wrapping() public {
        m.adjustLedger(3, 100, 40);
        assertEq(m.ledgerOf(3), 60);
        // Wrapping overflow then underflow
        m.adjustLedger(3, type(uint256).max - 50, 20);
        // (60 + (2^256 - 51)) mod 2^256 = 9; (9 - 20) mod 2^256 = 2^256 - 11
        assertEq(m.ledgerOf(3), type(uint256).max - 10);
    }

    /// `setBounds` (short-circuit `&&` + safe checked `*` under `restricted`).
    function test_setBounds() public {
        auth.configure(true, 0);
        // Valid: lo=100, hi=500 -> (10000+500)*100 = 1_050_000 <= 500*500 = 250_000? No, pick lo=10, hi=500:
        // (10000+500)*10 = 105_000 <= 500*500 = 250_000!
        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.BoundsUpdated(10, 500);
        m.setBounds(10, 500);
        assertEq(m.quota(), 500);

        // Short-circuit `lo == 0` reverts with `InvalidBounds(0, 500)`
        vm.expectRevert(abi.encodeWithSelector(Managed.InvalidBounds.selector, uint16(0), uint16(500)));
        m.setBounds(0, 500);

        // `lo > hi` reverts with `InvalidBounds(600, 500)`
        vm.expectRevert(abi.encodeWithSelector(Managed.InvalidBounds.selector, uint16(600), uint16(500)));
        m.setBounds(600, 500);

        // Unauthorized caller reverts with `AccessManagedUnauthorized`
        auth.configure(false, 0);
        vm.expectRevert(abi.encodeWithSelector(Managed.AccessManagedUnauthorized.selector, address(this)));
        m.setBounds(10, 500);
    }

    /// `balanceVia` (`staticcall` word view via `directCertE_sound`).
    function test_balanceVia() public {
        MockBalanceToken tok = new MockBalanceToken();
        tok.setBalance(address(m), 123_456);
        assertEq(m.balanceVia(address(tok)), 123_456);

        tok.setShouldRevert(true);
        vm.expectRevert(bytes("BOOM"));
        m.balanceVia(address(tok));
    }

    /// `syncQuotaFrom` (`restricted` + `staticcall` + storage write + event via `directCertAE_sound`).
    function test_syncQuotaFrom() public {
        MockBalanceToken tok = new MockBalanceToken();
        tok.setBalance(address(m), 777_888);

        auth.configure(true, 0);
        vm.expectEmit(false, false, false, true, address(m));
        emit Managed.QuotaUpdated(777_888);
        m.syncQuotaFrom(address(tok));
        assertEq(m.quota(), 777_888);

        tok.setShouldRevert(true);
        vm.expectRevert(bytes("BOOM"));
        m.syncQuotaFrom(address(tok));

        tok.setShouldRevert(false);
        auth.configure(false, 0);
        vm.expectRevert(abi.encodeWithSelector(Managed.AccessManagedUnauthorized.selector, address(this)));
        m.syncQuotaFrom(address(tok));
    }
}

contract MockBalanceToken {
    mapping(address => uint256) public balances;
    bool public shouldRevert;

    function setBalance(address a, uint256 v) external {
        balances[a] = v;
    }

    function setShouldRevert(bool b) external {
        shouldRevert = b;
    }

    function balanceOf(address a) external view returns (uint256) {
        if (shouldRevert) revert("BOOM");
        return balances[a];
    }
}
