// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `bytesN(<calldata bytes slice>)` as an argument of a typed external `view` call. A modifier
// passes `msg.data` (through an inlined `_msgData()` helper) to an internal check whose
// `bytes calldata` parameter is sliced, `bytes4(data[0:4])`, and handed, with named
// arguments, to an interface staticcall. Variants: parameter bounds (a non-zero start, a
// slice shorter than four bytes, bounds out of range), `msg.data` and a root `bytes calldata`
// parameter as the slice base, and sibling arguments with a state write and with a reverting
// helper, before and after the slice.

interface ICallPolicy {
    function canCall(address caller, address target, bytes4 selector) external view returns (bool);
    function checkFirst(bytes4 selector, address caller) external view returns (bool);
}

abstract contract ContextBase {
    function _msgSender() internal view virtual returns (address) {
        return msg.sender;
    }

    function _msgData() internal view virtual returns (bytes calldata) {
        return msg.data;
    }
}

contract CalldataSliceSelectorArgFixture is ContextBase {
    error Unauthorized(address caller);
    error Rejected(uint256 value);

    address private policy;
    uint256 private counter;
    uint256 private marks;

    modifier restricted() {
        _checkCanCall({caller: _msgSender(), data: _msgData()});
        _;
    }

    function _checkCanCall(address caller, bytes calldata data) internal view {
        require(
            ICallPolicy(policy).canCall({caller: caller, target: address(this), selector: bytes4(data[0:4])}),
            Unauthorized({caller: caller})
        );
    }

    function _checkWindow(bytes calldata data, uint256 start, uint256 end) internal view returns (bool) {
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(data[start:end]));
    }

    function _mark(uint256 v) internal returns (address) {
        marks = marks * 7 + v + 1;
        return msg.sender;
    }

    function _nonzero(uint256 v) internal view returns (address) {
        if (v == 0) revert Rejected(v);
        return msg.sender;
    }

    function setPolicy(address p) external {
        policy = p;
    }

    function bump(uint256 x) external restricted returns (uint256) {
        counter += x;
        return counter;
    }

    function ping() external restricted {
        counter += 1;
    }

    function window(uint256 start, uint256 end) external returns (bool) {
        counter += 1;
        return _checkWindow(_msgData(), start, end);
    }

    function direct(uint256 start) external view returns (bool) {
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(msg.data[start:]));
    }

    function param(bytes calldata payload, uint256 start) external returns (bool) {
        counter += 1;
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(payload[start:]));
    }

    function writeBefore(uint256 v, uint256 start, uint256 end) external returns (bool) {
        return ICallPolicy(policy).canCall(_mark(v), address(this), bytes4(msg.data[start:end]));
    }

    function writeAfter(uint256 v, uint256 start, uint256 end) external returns (bool) {
        return ICallPolicy(policy).checkFirst(bytes4(msg.data[start:end]), _mark(v));
    }

    function revertBefore(uint256 v, uint256 start, uint256 end) external view returns (bool) {
        return ICallPolicy(policy).canCall(_nonzero(v), address(this), bytes4(msg.data[start:end]));
    }

    function revertAfter(uint256 v, uint256 start, uint256 end) external view returns (bool) {
        return ICallPolicy(policy).checkFirst(bytes4(msg.data[start:end]), _nonzero(v));
    }

    function read() external view returns (uint256, uint256) {
        return (counter, marks);
    }
}

/// Shapes that keep the rejection: a slice conversion outside an ordered argument list
/// (`abi.encodePacked`) and a slice of a helper call result.
contract CalldataSliceSelectorArgUnsupported is ContextBase {
    function packed(uint256 start) external pure returns (bytes memory) {
        return abi.encodePacked(bytes4(msg.data[start:]));
    }

    function helperBase(address policy, uint256 start) external view returns (bool) {
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(_msgData()[start:]));
    }
}

/// The policy accounts of the differential campaign (EVM side only). `mode` 0 allows,
/// 1 denies, 2 reverts with its whole calldata (so the caller's encoded arguments reach the
/// observed revert data byte for byte), 3 allows exactly when a selector word (the third
/// argument of `canCall`, the first of `checkFirst`) equals `expected`.
contract CalldataSliceSelectorPolicy {
    uint256 private immutable mode;
    bytes32 private immutable expected;

    constructor(uint256 mode_, bytes32 expected_) {
        mode = mode_;
        expected = expected_;
    }

    fallback() external {
        uint256 m = mode;
        bytes32 e = expected;
        assembly {
            if eq(m, 2) {
                calldatacopy(0, 0, calldatasize())
                revert(0, calldatasize())
            }
            let r := iszero(eq(m, 1))
            if eq(m, 3) { r := or(eq(calldataload(68), e), eq(calldataload(4), e)) }
            mstore(0, r)
            return(0, 32)
        }
    }
}
