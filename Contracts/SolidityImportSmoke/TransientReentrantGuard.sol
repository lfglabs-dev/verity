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

/// A transient `nonReentrant` guard around a forwarded `(bool, bytes memory)` tuple whose
/// private helper ends with a value-free external `CALL`: after the call only the modifier
/// tail runs (the transient lock reset, and in `guardedPingPair` a persistent trace write),
/// the post-CALL state access admitted by #2940 inside a forwarded tuple call tree (#2803).
/// `guardedPair` is exactly that shape with a lock-only modifier; a re-entrant callback hits
/// the lock in both, and `observeDuringCallback` records the lock as seen mid-call.
contract TransientGuardForwardedTuple {
    uint256 public trace;
    uint256 public observed;
    bool private transient _locked;

    error Reentrant();

    modifier lockOnly() {
        require(!_locked);
        _locked = true;
        _;
        _locked = false;
    }

    modifier nonReentrant() {
        if (_locked) revert Reentrant();
        _locked = true;
        _;
        trace = (trace % (1 << 200)) * 16 + 14;
        _locked = false;
    }

    function _pingPair(address target, uint256 x) private returns (bool ok, bytes memory data) {
        ok = x % 2 == 0;
        data = abi.encode(x, trace);
        ITransientReentrantHook(target).ping();
    }

    function guardedPair(address target, uint256 x) external lockOnly returns (bool, bytes memory) {
        return _pingPair(target, x);
    }

    function guardedPingPair(address target, uint256 x)
        external
        nonReentrant
        returns (bool, bytes memory)
    {
        trace = (trace % (1 << 200)) * 16 + 1;
        return _pingPair(target, x);
    }

    function observeDuringCallback() external returns (bool) {
        observed = _locked ? 2 : 1;
        return _locked;
    }

    function read() external view returns (uint256, uint256, bool) {
        return (trace, observed, _locked);
    }
}
