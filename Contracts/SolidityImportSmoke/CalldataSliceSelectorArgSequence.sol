// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `bytesN(<calldata bytes slice>)` as an ordered ABI-encoding argument: an argument of a typed
// external `view` call and of `abi.encode`. A modifier passes `msg.data` (through an inlined
// `_msgData()` helper) to an internal check whose `bytes calldata` parameter is sliced,
// `bytes4(data[0:4])`, and handed, with named arguments, to an interface staticcall. Variants:
// parameter bounds (a non-zero start, a slice shorter than four bytes, bounds out of range),
// `msg.data` and a root `bytes calldata` parameter as the slice base, and sibling arguments
// with a state write and with a reverting helper, before and after the slice. The `weigh*`
// calls return a word, so the encoded selector argument is observable in the result.

interface ICallPolicy {
    function canCall(address caller, address target, bytes4 selector) external view returns (bool);
    function checkFirst(bytes4 selector, address caller) external view returns (bool);
    function weigh(address caller, address target, bytes4 selector) external view returns (uint256);
    function weighFirst(bytes4 selector, address caller) external view returns (uint256);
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

    function weighWindow(uint256 start, uint256 end) external view returns (uint256) {
        return ICallPolicy(policy).weigh(msg.sender, address(this), bytes4(msg.data[start:end]));
    }

    function weighParam(bytes calldata payload, uint256 start, uint256 end) external view returns (uint256) {
        return ICallPolicy(policy).weigh(msg.sender, address(this), bytes4(payload[start:end]));
    }

    function weighWrite(uint256 v, uint256 start, uint256 end) external returns (uint256) {
        return ICallPolicy(policy).weigh(_mark(v), address(this), bytes4(msg.data[start:end]));
    }

    function weighWriteFirst(uint256 v, uint256 start, uint256 end) external returns (uint256) {
        return ICallPolicy(policy).weighFirst(bytes4(msg.data[start:end]), _mark(v));
    }

    function weighReject(uint256 v, uint256 start, uint256 end) external view returns (uint256) {
        return ICallPolicy(policy).weigh(_nonzero(v), address(this), bytes4(msg.data[start:end]));
    }

    function weighRejectFirst(uint256 v, uint256 start, uint256 end) external view returns (uint256) {
        return ICallPolicy(policy).weighFirst(bytes4(msg.data[start:end]), _nonzero(v));
    }

    // `abi.encode` with a state-writing sibling is an ordered list, like an external call's.
    function encodedMark(uint256 v, uint256 start, uint256 end) external returns (bytes memory) {
        return abi.encode(_mark(v), bytes4(msg.data[start:end]));
    }

    function encodedMarkAfter(uint256 v, uint256 start, uint256 end) external returns (bytes memory) {
        return abi.encode(bytes4(msg.data[start:end]), _mark(v));
    }

    function encodedMarkParam(bytes calldata payload, uint256 v, uint256 start)
        external
        returns (bytes memory)
    {
        return abi.encode(_mark(v), bytes4(payload[start:]), payload.length);
    }

    function read() external view returns (uint256, uint256) {
        return (counter, marks);
    }
}

/// Shapes that keep the rejection: a slice conversion outside an ordered argument list
/// (`abi.encodePacked`, and an `abi.encode` whose other arguments cannot write state), a slice of
/// a helper call result, of an element of a `bytes[]` and a slice bound that writes state.
contract CalldataSliceSelectorArgUnsupported is ContextBase {
    uint256 private ticks;

    function packed(uint256 start) external pure returns (bytes memory) {
        return abi.encodePacked(bytes4(msg.data[start:]));
    }

    function encodedPlain(uint256 start, uint256 end) external pure returns (bytes memory) {
        return abi.encode(bytes4(msg.data[start:end]), start);
    }

    function helperBase(address policy, uint256 start) external view returns (bool) {
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(_msgData()[start:]));
    }

    function elementBase(address policy, bytes[] calldata items, uint256 index)
        external
        view
        returns (bool)
    {
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(items[index][0:4]));
    }

    function _tick(uint256 v) internal returns (uint256) {
        ticks += v;
        return 4;
    }

    function effectfulBound(address policy, uint256 v) external returns (bool) {
        return ICallPolicy(policy).canCall(msg.sender, address(this), bytes4(msg.data[_tick(v):]));
    }
}
