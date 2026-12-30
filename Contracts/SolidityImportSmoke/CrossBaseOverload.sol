// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {scaled} from "./CrossBaseOverloadFree.sol";

function scaled(uint256 a, uint256 b) pure returns (uint256) {
    unchecked {
        return a * 5 + b * 7 + 2;
    }
}

interface INamed {
    // External declarations that share a name with internal overloads.
    function step(bytes32 a) external returns (uint256);
    function level() external view returns (uint256);
}

library Tally {
    function bump(uint256 a) internal pure returns (uint256) {
        unchecked {
            return a + 11;
        }
    }

    function bump(uint256 a, uint256 b) internal pure returns (uint256) {
        unchecked {
            return bump(a) * 13 + b;
        }
    }
}

/// Every body appends its own tag, so a call of another overload leaves another trace.
abstract contract Trace {
    uint256 internal trace;

    function mark(uint256 tag, uint256 word) internal {
        unchecked {
            trace = trace * 257 + tag * 65537 + word;
        }
    }
}

abstract contract Root is Trace {
    function step(uint256 a) internal virtual {
        mark(1, a);
    }

    function step(uint256 a, uint256 b) internal virtual {
        mark(2, a ^ b);
    }

    function pick(uint8 a) internal virtual returns (uint256) {
        mark(3, a);
        return 3;
    }

    function pick(address a) internal virtual returns (uint256) {
        mark(4, uint160(a));
        return 4;
    }

    function pick(string memory a) internal virtual returns (uint256) {
        mark(5, bytes(a).length);
        return 5;
    }

    function pick(uint256[] storage a) internal virtual returns (uint256) {
        mark(6, a.length);
        return 6;
    }

    function pair(uint256 a) internal virtual returns (uint256, uint256) {
        mark(7, a);
        return (a, 7);
    }

    function hook(uint256 a) internal virtual;

    function secret(uint256 a) private {
        mark(8, a);
    }

    // Calls written in a base: each starts from the overload named here.
    function rootCalls(uint256 a) internal {
        step(a);
        step(a, 9);
        hook(a);
        secret(a);
    }
}

abstract contract Left is Root {
    function step(uint256 a) internal virtual override {
        mark(21, a);
        super.step(a);
    }

    function hook(address a) internal {
        mark(22, uint160(a));
    }

    function secret(address a) private {
        mark(23, uint160(a));
    }

    function leftCalls(uint256 a) internal {
        step(a);
        hook(a);
        hook(address(uint160(a)));
        secret(address(uint160(a)));
    }
}

abstract contract Right is Root {
    function step(uint256 a) internal virtual override {
        mark(31, a);
        super.step(a);
    }

    function step(uint256 a, uint256 b) internal virtual override {
        mark(32, a & b);
        super.step(a, b);
    }
}

// `Other.turn` and `Turn.turn` are unrelated until `CrossBaseOverload` joins them.
abstract contract Turn is Trace {
    function turn(uint256 a) internal virtual {
        mark(41, a);
    }

    function turn() internal virtual {
        mark(42, 0);
    }
}

abstract contract Other is Trace {
    function turn(uint256 a) internal virtual {
        mark(43, a);
    }

    function turn(uint256 a, uint256 b) internal virtual {
        mark(44, a ^ b);
    }
}

abstract contract TurnMore is Turn {
    function turn(uint256 a) internal virtual override {
        mark(45, a);
        super.turn(a);
    }

    function turn() internal virtual override {
        mark(46, 0);
        super.turn();
    }
}

contract CrossBaseOverload is INamed, Left, Right, Turn, Other, TurnMore {
    uint256 public override level;
    uint256[] internal list;

    // The overloads this contract adds.
    function step() internal {
        mark(51, 0);
    }

    function step(bytes32 a) external returns (uint256) {
        mark(52, uint256(a));
        return trace;
    }

    function pick(uint256 a) internal returns (uint256) {
        mark(53, a);
        return 53;
    }

    function pick(address payable a, bool b) internal returns (uint256) {
        mark(54, b ? uint160(address(a)) : 0);
        return 54;
    }

    function pick(bytes memory a) internal returns (uint256) {
        mark(55, a.length);
        return 55;
    }

    function pick(uint256[] memory a) internal returns (uint256) {
        mark(56, a.length);
        return 56;
    }

    function pair(uint256 a, uint256 b) internal returns (uint256, uint256) {
        mark(57, a ^ b);
        return (b, a);
    }

    // The overrides it gives.
    function step(uint256 a) internal override(Left, Right) {
        mark(61, a);
        super.step(a);
    }

    function step(uint256 a, uint256 b) internal override(Root, Right) {
        mark(64, a);
        super.step(a, b);
    }

    function hook(uint256 a) internal override {
        mark(62, a);
    }

    function turn(uint256 a) internal override(Turn, Other, TurnMore) {
        mark(63, a);
        super.turn(a);
    }

    function turn() internal override(Turn, TurnMore) {
        mark(65, 0);
        super.turn();
    }

    // External entry points.
    function byArity(uint256 a) external returns (uint256) {
        step();
        step(a);
        step(a, 5);
        return trace;
    }

    function fromBases(uint256 a) external returns (uint256) {
        rootCalls(a);
        leftCalls(a);
        return trace;
    }

    function qualified(uint256 a) external returns (uint256) {
        Root.step(a);
        Left.step(a);
        Right.step(a, 3);
        super.step(a);
        super.step(a, 7);
        return trace;
    }

    function unrelatedBases(uint256 a) external returns (uint256) {
        turn(a);
        turn();
        turn(a, 6);
        super.turn(a);
        return trace;
    }

    function byScalar(uint256 a) external returns (uint256 r) {
        r = pick(a);
        r = r * 100 + pick(300);
        r = r * 100 + pick(address(uint160(a)));
        r = r * 100 + pick(payable(address(uint160(a))), a % 2 == 0);
    }

    function byText(uint256 a) external returns (uint256 r) {
        string memory s = "text";
        bytes memory b = abi.encode(a);
        r = pick(s);
        r = r * 100 + pick(b);
    }

    function byLocation(uint256 a) external returns (uint256 r) {
        uint256[] memory m = new uint256[](3);
        m[0] = a;
        r = pick(m);
    }

    function byTuple(uint256 a) external returns (uint256) {
        (uint256 x, uint256 y) = pair(a);
        (uint256 z, uint256 w) = pair(a, 4);
        unchecked {
            return x * 3 + y * 5 + z * 7 + w * 11 + trace;
        }
    }

    function outside(uint256 a) external returns (uint256) {
        level = scaled(a);
        level = level ^ scaled(a, 2);
        level = level ^ Tally.bump(a, 3);
        return level;
    }

    function read(uint256) external view returns (uint256) {
        return trace ^ level;
    }
}
