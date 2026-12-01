// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

library BatchTransientSlot {
    type BoolSlot is bytes32;

    function asBool(bytes32 slot) internal pure returns (BoolSlot) {
        return BoolSlot.wrap(slot);
    }

    function tload(BoolSlot slot) internal view returns (bool value) {
        assembly ("memory-safe") {
            value := tload(slot)
        }
    }

    function tstore(BoolSlot slot, bool value) internal {
        assembly ("memory-safe") {
            tstore(slot, value)
        }
    }
}

interface ISolvencyEngine {
    function onAction(address account, uint256 delta) external;
    function isSolvent(address account, uint256 balance, uint256 debt) external view returns (bool);
}

contract MockSolvencyEngine is ISolvencyEngine {
    uint256 public totalEngineCalls;
    uint256 public lastDelta;

    error EngineRejected(uint256 delta);

    function onAction(address, uint256 delta) external {
        if (delta == 999) revert EngineRejected(delta);
        totalEngineCalls += 1;
        lastDelta = delta;
    }

    function isSolvent(address, uint256 balance, uint256 debt) external pure returns (bool) {
        return balance >= debt;
    }
}

/// Self-contained fixture exercising in-place self-`delegatecall` batching with:
/// - transient `_inBatch` flag + hashed-slot transient deferred-check queue + UDVT `nonReentrant`
/// - `_isBatchable(bytes4)` selector gate excluding `executeBatch`
/// - multi-scalar and struct+dynamic-bytes batchable actions with `msg.sender` preservation
/// - nested external `CALL` inside batched actions and post-loop deferred `STATICCALL` solvency checks
/// - custom-error, `Error(string)`, and empty-revert bubbling with full persistent + transient rollback
contract SelfDelegateBatchFixture {
    using BatchTransientSlot for *;

    // keccak256("verity.batch.reentrancy.lock")
    bytes32 private constant LOCK_SLOT =
        0x7a4f9d3b8c2e1f6a5b4c3d2e1f0a9b8c7d6e5f4a3b2c1d0e9f8a7b6c5d4e3f00;
    bytes32 private constant QUEUE_BASE = keccak256("verity.batch.deferred.queue");

    bool private transient _inBatch;
    uint256 private transient _queuedCount;

    address private engine;
    mapping(address => uint256) private balances;
    mapping(address => uint256) private debts;
    address private lastCaller;
    uint256 private lastNoteLen;
    uint256 private totalActions;

    struct BorrowSpec {
        address account;
        uint256 amount;
        bytes note;
    }

    error Reentrant();
    error UnsupportedAction(bytes4 selector);
    error ExecutionFailed();
    error Insolvent(address account);
    error ZeroAmount();

    modifier nonReentrant() {
        if (LOCK_SLOT.asBool().tload()) revert Reentrant();
        LOCK_SLOT.asBool().tstore(true);
        _;
        LOCK_SLOT.asBool().tstore(false);
    }

    function setEngine(address engine_) external {
        engine = engine_;
    }

    function deposit(address account, uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        balances[account] += amount;
        lastCaller = msg.sender;
        totalActions += 1;
        ISolvencyEngine(engine).onAction(account, amount);
    }

    function borrow(BorrowSpec calldata spec) external {
        if (spec.amount == 0) revert ZeroAmount();
        debts[spec.account] += spec.amount;
        lastCaller = msg.sender;
        lastNoteLen = spec.note.length;
        totalActions += 1;
        ISolvencyEngine(engine).onAction(spec.account, spec.amount);
        if (_inBatch) {
            _queueCheck(spec.account);
        } else {
            _checkSolvent(spec.account);
        }
    }

    function failEmpty() external pure {
        assembly ("memory-safe") {
            revert(0, 0)
        }
    }

    function failString() external pure {
        revert("batch-error");
    }

    function executeBatch(bytes[] calldata data) external nonReentrant {
        _inBatch = true;

        for (uint256 i = 0; i < data.length; ++i) {
            bytes4 selector = bytes4(data[i][:4]);
            require(_isBatchable(selector), UnsupportedAction(selector));

            (bool success, bytes memory result) = address(this).delegatecall(data[i]);
            if (!success) {
                if (result.length == 0) revert ExecutionFailed();
                assembly ("memory-safe") {
                    revert(add(result, 32), mload(result))
                }
            }
        }

        _inBatch = false;
        _drainChecks();
    }

    function dispatchRaw(bytes calldata payload) external returns (bytes memory) {
        (bool success, bytes memory result) = address(this).delegatecall(payload);
        if (!success) {
            assembly ("memory-safe") {
                revert(add(result, 32), mload(result))
            }
        }
        return result;
    }

    function readAccount(address account)
        external
        view
        returns (uint256, uint256, address, uint256, uint256, bool)
    {
        return (balances[account], debts[account], lastCaller, lastNoteLen, totalActions, _inBatch);
    }

    function _queueCheck(address account) private {
        uint256 key = uint256(uint160(account));
        uint256 count = _queuedCount;
        for (uint256 i = 0; i < count; ++i) {
            if (_queuedAt(i) == key) return;
        }
        bytes32 slot = QUEUE_BASE;
        assembly ("memory-safe") {
            tstore(add(slot, count), key)
        }
        _queuedCount = count + 1;
    }

    function _drainChecks() private {
        uint256 count = _queuedCount;
        for (uint256 i = 0; i < count; ++i) {
            address account = address(uint160(_queuedAt(i)));
            _checkSolvent(account);
        }
        _queuedCount = 0;
    }

    function _queuedAt(uint256 index) private view returns (uint256 key) {
        bytes32 slot = QUEUE_BASE;
        assembly ("memory-safe") {
            key := tload(add(slot, index))
        }
    }

    function _checkSolvent(address account) private view {
        uint256 bal = balances[account];
        uint256 dbt = debts[account];
        if (!ISolvencyEngine(engine).isSolvent(account, bal, dbt)) {
            revert Insolvent(account);
        }
    }

    function _isBatchable(bytes4 selector) private pure returns (bool) {
        return selector == this.deposit.selector || selector == this.borrow.selector
            || selector == this.failEmpty.selector || selector == this.failString.selector;
    }

    // Fail-closed control: linear slot 0 (< 2^128) via parameterized TransientSlot wrapper
    // alongside a transient state variable must stay rejected.
    function badLinearSlotRejected() external returns (bool) {
        _inBatch = true;
        return bytes32(uint256(0)).asBool().tload();
    }
}
