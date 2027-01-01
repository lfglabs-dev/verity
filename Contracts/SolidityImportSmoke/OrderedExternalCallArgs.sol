// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

type Handle is bytes32;

interface IComputePeer {
    function step(uint256 tag) external returns (uint256);
    function makeHandle(uint256 seed) external returns (Handle);
    function selectHandle(bool cond, Handle a, Handle b) external returns (Handle);
}

/// @notice Non-commuting stateful callee used for observable evaluation-order differential tests.
/// Each call appends its tag into `trace = trace * 100 + tag` (non-commutative) and increments
/// `calls`; calling `step(failTag)` reverts with `StepFailed(tag, trace)` carrying the trace seen
/// before the failing call.
contract OrderedPeer is IComputePeer {
    error StepFailed(uint256 tag, uint256 seenTrace);

    uint256 public trace;
    uint256 public failTag;
    uint256 public calls;

    constructor(uint256 nextFailTag) {
        failTag = nextFailTag;
    }

    function step(uint256 tag) external returns (uint256) {
        if (failTag != 0 && tag == failTag) {
            revert StepFailed(tag, trace);
        }
        unchecked {
            trace = trace * 100 + tag;
            calls += 1;
        }
        return trace;
    }

    function makeHandle(uint256 seed) external returns (Handle) {
        unchecked {
            uint256 tag = 30 + seed;
            trace = trace * 100 + tag;
            calls += 1;
        }
        return Handle.wrap(bytes32(trace));
    }

    function selectHandle(bool cond, Handle a, Handle b) external returns (Handle) {
        unchecked {
            trace = trace * 100 + 40;
            calls += 1;
        }
        return cond ? a : b;
    }
}

library HandleOps {
    function zero(IComputePeer peer) internal returns (Handle) {
        return peer.makeHandle(0);
    }

    function pick(IComputePeer peer, bool cond, Handle a, Handle b) internal returns (Handle) {
        return peer.selectHandle(cond, a, b);
    }
}

/// @notice Positional scalar arguments of direct internal/library helper calls containing
/// plain typed external interface calls (direct and via inlined helpers), with non-commuting
/// callee effects, reverting-argument rollbacks, interleaved storage reads, and UDVT scalars.
contract OrderedExternalCallArgs {
    uint256 public counter;

    function _combine2(uint256 a, uint256 b) internal pure returns (uint256) {
        return a * 10_000 + b;
    }

    function _combine3(uint256 a, uint256 b, uint256 c) internal pure returns (uint256) {
        return a * 1_000_000 + b * 1_000 + c;
    }

    function _bumpAndCall(IComputePeer peer, uint256 tag) internal returns (uint256) {
        counter += 1;
        return peer.step(tag);
    }

    /// @notice Two non-commuting typed external interface calls as positional scalar arguments.
    function twoExternalArgs(IComputePeer peer, uint256 tagA, uint256 tagB) external returns (uint256) {
        return _combine2(peer.step(tagA), peer.step(tagB));
    }

    /// @notice Interleaved external call, storage read, and second external call: `counter` is
    /// read after the first argument's mutation and before the second argument's mutation.
    function interleavedStorageAndExternal(IComputePeer peer, uint256 tagA, uint256 tagB)
        external
        returns (uint256)
    {
        return _combine3(_bumpAndCall(peer, tagA), counter, _bumpAndCall(peer, tagB));
    }

    /// @notice UDVT scalar locals alongside an inlined library helper making a typed external call.
    function udvtHelperWithExternalArg(IComputePeer peer, bool flag, Handle h) external returns (Handle) {
        return HandleOps.pick(peer, flag, h, HandleOps.zero(peer));
    }
}
