// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Solidity low-level call results bound to locals the source declared earlier:
// `(bool ok, bytes memory ret) = target.call(payload);` over pre-declared locals, for the
// value-free `call`, the value-carrying `call{value: v}`, `staticcall` and the
// `address(this).delegatecall` forms. Each root observes a different part of the outcome:
// the success bit alone, the complete return data alone, both, a payload that depends on a
// selector and an argument, and a buffer rebound by two calls in a row.
interface IAssignmentProbe {
    function probe(uint256 a) external returns (bytes32);
}

struct Box { uint256 tag; bytes data; }

contract LowLevelCallAssignmentFixture {
    // `IAssignmentProbe.probe.selector`.
    bytes4 internal constant PROBE = 0x12345678;

    uint256 public calls;
    bytes32 public lastWord;
    uint256 public lastLength;

    // Value-free `.call(payload)` in assignment position, then a post-call storage write.
    function forward(address target, uint256 a) external returns (bool, uint256) {
        bool ok;
        bytes memory ret;
        (ok, ret) = target.call(abi.encodeWithSelector(PROBE, a));
        calls += 1;
        lastLength = ret.length;
        return (ok, ret.length);
    }

    // Only the success component is named; the returndata component is elided.
    function successOnly(address target, uint256 a) external returns (bool) {
        bool ok;
        (ok, ) = target.call(abi.encodeWithSelector(PROBE, a));
        calls += 1;
        return ok;
    }

    // Only the returndata component is named; the success component is elided.
    function dataOnly(address target, uint256 a) external returns (uint256) {
        bytes memory ret;
        (, ret) = target.call(abi.encodeWithSelector(PROBE, a));
        lastLength = ret.length;
        return ret.length;
    }

    // The value-carrying form, with the value a parameter.
    function callValue(address target, uint256 v, uint256 a)
        external payable returns (bool, uint256)
    {
        bool ok;
        bytes memory ret;
        (ok, ret) = target.call{value: v}(abi.encodeWithSelector(PROBE, a));
        lastWord = bytes32(ret.length);
        return (ok, ret.length);
    }

    // `staticcall` in assignment position: no value, the callee runs in a static context.
    function probeStatic(address target, uint256 a) external returns (bool, uint256) {
        bool ok;
        bytes memory ret;
        (ok, ret) = target.staticcall(abi.encodeWithSelector(PROBE, a));
        lastLength = ret.length;
        return (ok, ret.length);
    }

    // One buffer rebound by two calls in a row, the second with a different transport.
    function reuse(address first, address second, uint256 a) external returns (bool, uint256) {
        bool ok;
        bytes memory ret;
        (ok, ret) = first.call(abi.encodeWithSelector(PROBE, a));
        (ok, ret) = second.staticcall(abi.encodeWithSelector(PROBE, a));
        lastLength = ret.length;
        return (ok, ret.length);
    }

    // A failed assignment forwards the complete revert payload, as a call site does.
    function forwarded(address target, uint256 a) external returns (uint256) {
        bool ok;
        bytes memory ret;
        (ok, ret) = target.call(abi.encodeWithSelector(PROBE, a));
        if (!ok) {
            assembly { revert(add(ret, 0x20), mload(ret)) }
        }
        return ret.length;
    }

    // The payload bytes after a later allocation: `extract_returndata` allocates
    // `32 + roundUp(returndatasize())` at the free pointer, so a short answer's allocation
    // must leave the pointer where solc does or the next allocation clobbers `ret`.
    function payloadAfterAllocation(address target, uint256 a) external returns (bytes32) {
        bool ok;
        bytes memory ret;
        (ok, ret) = target.call(abi.encodeWithSelector(PROBE, a));
        bytes memory pad = abi.encode(a, a);
        lastWord = keccak256(abi.encodePacked(ret, pad, ok));
        return lastWord;
    }

    // `address(this).delegatecall(payload)` in assignment position. The callee runs in this
    // contract's context, so the caller writes no storage after it.
    function delegated(bytes memory payload) external returns (bool, uint256) {
        bool ok;
        bytes memory ret;
        (ok, ret) = address(this).delegatecall(payload);
        return (ok, ret.length);
    }

    // A header-consuming use of the rebound returndata: storing it into a memory struct's `bytes`
    // member binds the buffer header, which physically reads the length word at `pointer - 32`,
    // so an unheadered buffer would read the wrong length.
    function delegatedBox(bytes memory payload) external returns (uint256, bytes32) {
        bool ok;
        bytes memory ret;
        (ok, ret) = address(this).delegatecall(payload);
        Box memory b = Box(1, ret);
        return (b.data.length, keccak256(b.data));
    }

    // The callee the `delegated` roots dispatch to: pure, so a caller may return after it.
    function ping(uint256 a) external pure returns (uint256) {
        return a + 1;
    }

    // A void self-callee, so a `delegatecall` to it succeeds with empty returndata.
    function noop() external {}
}
