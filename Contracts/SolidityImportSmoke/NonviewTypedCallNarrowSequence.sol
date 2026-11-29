// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// State-changing typed interface calls returning one narrow word (#2842): `uint8`, `int8`,
// `int128`, `int256`, `bytes1`, `bytes4`, `bytes16`, an `enum` and a contract type, used and
// discarded, and `payable` callees called without value (one word and a tuple). solc validates
// each word against its type and reverts with no data on a dirty one. Every entry point stores
// the value in `seen` and then reads `total`, which a re-entering callee writes through `poke`.
// `check_nonview_typed_call.py --case narrow` runs it A/B/C against `ReentrantCallbackHook`.

enum Mode { First, Second, Third }

interface INarrowPeer {
    function ping() external;
}

interface INarrowTarget {
    function small() external returns (uint8);
    function signedSmall() external returns (int8);
    function signedHalf() external returns (int128);
    function signedWide() external returns (int256);
    function fixedSmall() external returns (bytes1);
    function fixedSelector() external returns (bytes4);
    function fixedHalf() external returns (bytes16);
    function mode() external returns (Mode);
    function peer() external returns (INarrowPeer);
    function paid() external payable returns (uint256);
    function paidPair() external payable returns (uint256, uint256);
}

contract NonviewTypedCallNarrowSequence {
    error Refused(uint256 code);

    uint256 public total;
    uint256 public seen;
    uint256 public mark;

    function poke(uint256 value) external {
        total = value;
    }

    function refuse() external pure {
        revert Refused(9);
    }

    function smallWord(address target) external {
        seen = INarrowTarget(target).small();
        mark = total;
    }

    function signedSmallWord(address target) external {
        seen = uint256(int256(INarrowTarget(target).signedSmall()));
        mark = total;
    }

    function signedHalfWord(address target) external {
        seen = uint256(int256(INarrowTarget(target).signedHalf()));
        mark = total;
    }

    function signedWideWord(address target) external {
        seen = uint256(INarrowTarget(target).signedWide());
        mark = total;
    }

    function fixedSmallWord(address target) external {
        seen = uint256(bytes32(INarrowTarget(target).fixedSmall()));
        mark = total;
    }

    function fixedSelectorWord(address target) external {
        seen = uint256(bytes32(INarrowTarget(target).fixedSelector()));
        mark = total;
    }

    function fixedHalfWord(address target) external {
        seen = uint256(bytes32(INarrowTarget(target).fixedHalf()));
        mark = total;
    }

    function modeWord(address target) external {
        seen = uint256(INarrowTarget(target).mode());
        mark = total;
    }

    function peerWord(address target) external {
        seen = uint160(address(INarrowTarget(target).peer()));
        mark = total;
    }

    function discardedSigned(address target) external {
        INarrowTarget(target).signedSmall();
        mark = total;
    }

    function discardedMode(address target) external {
        INarrowTarget(target).mode();
        mark = total;
    }

    function paidWord(address target) external {
        seen = INarrowTarget(target).paid();
        mark = total;
    }

    function paidPairWords(address target) external {
        (uint256 first, uint256 second) = INarrowTarget(target).paidPair();
        seen = first + second;
        mark = total;
    }
}
