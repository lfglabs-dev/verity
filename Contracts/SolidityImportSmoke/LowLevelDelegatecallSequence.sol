// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28 <=0.8.38;

/// What an account must answer before `upgradeAndCall` accepts it as the next implementation.
interface IUpgradeTarget {
    function upgradeSlot() external view returns (bytes32);
}

/// A low-level `delegatecall` with an address-library result policy: a failed call bubbles its
/// revert data, or `DelegateFailed()` when it has none; a successful call that returns nothing
/// from an account without code is `NoCode(target)`.
library DelegateResult {
    error NoCode(address target);
    error DelegateFailed();

    function delegateTo(address target, bytes memory data) internal returns (bytes memory) {
        (bool ok, bytes memory ret) = target.delegatecall(data);
        return verify(target, ok, ret);
    }

    function verify(address target, bool ok, bytes memory ret) internal view returns (bytes memory) {
        if (!ok) {
            bubble(ret);
        } else {
            if (ret.length == 0 && target.code.length == 0) revert NoCode(target);
            return ret;
        }
    }

    function bubble(bytes memory ret) private pure {
        if (ret.length > 0) {
            assembly ("memory-safe") {
                revert(add(ret, 0x20), mload(ret))
            }
        } else {
            revert DelegateFailed();
        }
    }
}

/// The same policy, with the revert length read into a block-local name first.
library DelegateResultBound {
    function delegateTo(address target, bytes memory data) internal returns (bytes memory) {
        (bool ok, bytes memory ret) = target.delegatecall(data);
        return verify(target, ok, ret);
    }

    function verify(address target, bool ok, bytes memory ret) internal view returns (bytes memory) {
        if (!ok) {
            bubble(ret);
        } else {
            if (ret.length == 0 && target.code.length == 0) revert DelegateResult.NoCode(target);
            return ret;
        }
    }

    function bubble(bytes memory ret) private pure {
        if (ret.length > 0) {
            assembly ("memory-safe") {
                let size := mload(ret)
                revert(add(32, ret), size)
            }
        } else {
            revert DelegateResult.DelegateFailed();
        }
    }
}

/// A raw storage cell addressed by a constant slot.
library RawSlot {
    struct AddressCell {
        address value;
    }

    function addressAt(bytes32 slot) internal pure returns (AddressCell storage cell) {
        assembly ("memory-safe") {
            cell.slot := slot
        }
    }
}

/// An upgradeable implementation run behind a delegating proxy: the upgrade is admin-only and
/// proxy-only, checks the next implementation's answer with a `try` view call, writes the
/// implementation slot and its event, and then either delegatecalls the next implementation with
/// `data` or, for empty `data`, rejects a nonzero `msg.value`. The other roots delegatecall
/// directly, in the declaration, assignment and status-only forms.
contract LowLevelDelegatecallFixture {
    /// `keccak256("verity.smoke.delegatecall.implementation") - 1`.
    bytes32 internal constant IMPLEMENTATION_SLOT =
        0x18cb371b0e2f17ef72b7f64e510076fd8cc774d7a63c867c01854bcc39e056ac;
    address private immutable self_ = address(this);

    uint256 public counter;
    address public admin;
    bytes32 public lastWord;
    uint256 public lastValue;

    event Upgraded(address indexed implementation);

    error NotDelegated();
    error AlreadyInstalled();
    error NotAdmin(address caller);
    error UnsupportedSlot(bytes32 slot);
    error InvalidImplementation(address implementation);
    error ValueWithoutCall();

    modifier onlyDelegated() {
        if (address(this) == self_ || implementation() != self_) revert NotDelegated();
        _;
    }

    function implementation() public view returns (address) {
        return RawSlot.addressAt(IMPLEMENTATION_SLOT).value;
    }

    /// Installs this implementation in the proxy's slot once and makes the caller admin.
    function install() external {
        if (address(this) == self_) revert NotDelegated();
        if (implementation() != address(0)) revert AlreadyInstalled();
        RawSlot.addressAt(IMPLEMENTATION_SLOT).value = self_;
        admin = msg.sender;
    }

    /// Puts this implementation back in the slot (an upgrade or a delegate may have moved it).
    function restore() external {
        if (msg.sender != admin) revert NotAdmin(msg.sender);
        RawSlot.addressAt(IMPLEMENTATION_SLOT).value = self_;
    }

    function upgradeAndCall(address next, bytes memory data) external payable onlyDelegated {
        authorize(next);
        try IUpgradeTarget(next).upgradeSlot() returns (bytes32 slot) {
            if (slot != IMPLEMENTATION_SLOT) revert UnsupportedSlot(slot);
            setImplementationAndCall(next, data);
        } catch {
            revert InvalidImplementation(next);
        }
    }

    function authorize(address) internal view {
        if (msg.sender != admin) revert NotAdmin(msg.sender);
    }

    function setImplementationAndCall(address next, bytes memory data) private {
        if (next.code.length == 0) revert InvalidImplementation(next);
        RawSlot.addressAt(IMPLEMENTATION_SLOT).value = next;
        emit Upgraded(next);
        if (data.length > 0) {
            DelegateResultBound.delegateTo(next, data);
        } else if (msg.value > 0) {
            revert ValueWithoutCall();
        }
    }

    /// The direct form: require success and return the delegate's data.
    function forward(address target, bytes calldata data) external returns (bytes memory) {
        (bool ok, bytes memory ret) = target.delegatecall(data);
        require(ok);
        return ret;
    }

    /// The library form with its result policy.
    function delegated(address target, bytes calldata data) external returns (bytes memory) {
        return DelegateResult.delegateTo(target, data);
    }

    /// Results assigned to locals declared earlier; nothing reverts on failure.
    function probe(address target, bytes calldata data) external returns (bool, uint256) {
        bool ok;
        bytes memory ret;
        (ok, ret) = target.delegatecall(data);
        return (ok, ret.length);
    }

    /// Only the status is kept.
    function status(address target, bytes calldata data) external returns (bool) {
        (bool ok, ) = target.delegatecall(data);
        return ok;
    }
}

/// The delegate target. Its code runs in the caller's frame: the stores below write the caller's
/// storage, the log is the caller's, and `caller()` / `callvalue()` are the caller's. Operation byte `0` of the calldata;
/// words at byte offsets `1` and `33`.
contract LowLevelDelegatecallTarget {
    bytes32 private immutable answer;

    constructor(bytes32 word) {
        answer = word;
    }

    function upgradeSlot() external view returns (bytes32) {
        return answer;
    }

    fallback() external payable {
        assembly {
            let op := 0
            if calldatasize() { op := byte(0, calldataload(0)) }
            let a := calldataload(1)
            let b := calldataload(33)
            switch op
            case 1 { sstore(a, b) stop() }
            case 2 {
                for { let i := 0 } lt(i, a) { i := add(i, 1) } { mstore8(i, add(0xc0, i)) }
                revert(0, a)
            }
            case 3 {
                for { let i := 0 } lt(i, a) { i := add(i, 1) } { mstore8(i, add(1, i)) }
                return(0, a)
            }
            case 4 { sstore(2, caller()) sstore(3, callvalue()) stop() }
            case 5 { log2(0, 0, a, b) stop() }
            case 7 { invalid() }
            default { stop() }
        }
    }
}

/// A proxy whose implementation is fixed at deployment; it forwards every call with
/// `delegatecall` and returns or reverts with the implementation's data.
contract LowLevelDelegatecallProxy {
    address private immutable target;

    constructor(address implementation_) {
        target = implementation_;
    }

    fallback() external payable {
        address to = target;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), to, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
