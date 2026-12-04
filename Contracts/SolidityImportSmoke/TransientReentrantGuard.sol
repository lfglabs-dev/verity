// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ITransientReentrantHook {
    function ping() external;
}

/// Unmodified minimal snippet from issue #2800 (`bool private transient _locked` in a
/// `nonReentrant` modifier with `_;` between set and clear).
contract TransientGuardExample {
    uint256 public count;
    address public owner;
    bool private transient _locked;

    modifier nonReentrant() {
        require(!_locked);
        _locked = true;
        _;
        _locked = false;
    }

    function bump() external nonReentrant {
        count += 1;
    }
}

/// Synthetic transient guard combining both shapes from issue #2800:
/// - a `bool private transient _locked` reentrancy guard with `_;` between set and clear,
/// - an `address private transient _activeCaller` written in a modifier, read across an
///   internal helper (`_currentCaller`) and cleared after `_;`, packed with `_locked` in
///   transient slot 0 (separate from persistent slot 0 `count`),
/// - an external `CALL` inside the guarded region so a re-entrant callback observes both
///   transient fields and reverts on re-entry, while a revert leaves both cleared.
contract TransientReentrantGuard {
    uint256 public count;
    address public lastActor;
    uint256 public caughtReentries;
    address public observedActorDuringCallback;

    address private transient _activeCaller;
    bool private transient _locked;

    error Reentrant();
    error AlreadyActive();

    modifier nonReentrant() {
        if (_locked) revert Reentrant();
        _locked = true;
        _;
        _locked = false;
    }

    modifier withActiveCaller() {
        if (_activeCaller != address(0)) revert AlreadyActive();
        _activeCaller = msg.sender;
        _;
        _activeCaller = address(0);
    }

    function _currentCaller() internal view returns (address) {
        return _activeCaller;
    }

    function guardedPing(address target) external nonReentrant withActiveCaller returns (address) {
        address actor = _currentCaller();
        lastActor = actor;
        count += 1;
        ITransientReentrantHook(target).ping();
        return actor;
    }

    function guardedTryPing(address target)
        external
        nonReentrant
        withActiveCaller
        returns (uint256)
    {
        address actor = _currentCaller();
        lastActor = actor;
        count += 1;
        try ITransientReentrantHook(target).ping() {
            return 1;
        } catch {
            caughtReentries += 1;
            return 2;
        }
    }

    function guardedPingAndRevert(address target) external nonReentrant withActiveCaller {
        count += 1;
        ITransientReentrantHook(target).ping();
        require(false, "guarded rollback");
    }

    function observeDuringCallback() external returns (bool, address) {
        address actor = _currentCaller();
        observedActorDuringCallback = actor;
        return (_locked, actor);
    }

    function read() external view returns (uint256, address, uint256, address, bool, address) {
        return (
            count,
            lastActor,
            caughtReentries,
            observedActorDuringCallback,
            _locked,
            _activeCaller
        );
    }
}
