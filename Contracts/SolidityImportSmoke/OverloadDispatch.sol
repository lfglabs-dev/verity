// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Overloads that take the same arguments, so a wrong choice still imports and runs.
abstract contract Trail {
    uint256 internal trail;

    function mark(uint256 tag, uint256 word) internal {
        unchecked {
            trail = trail * 257 + tag * 65537 + word;
        }
    }
}

abstract contract PlainTurn is Trail {
    function pick(address a) internal virtual {
        mark(1, uint160(a));
    }

    function turn(uint256 a) internal virtual {
        mark(2, a);
    }
}

// Unrelated to `PlainTurn.turn` until `OverloadDispatch` overrides both.
abstract contract OtherTurn is Trail {
    function turn(uint256 a) internal virtual {
        mark(3, a);
    }
}

abstract contract MoreTurn is PlainTurn {
    function turn(uint256 a) internal virtual override {
        mark(4, a);
        super.turn(a);
    }

    // `turn` names `MoreTurn.turn` here and runs the most derived override.
    function callsFromBase(uint256 a) internal {
        pick(address(uint160(a)));
        turn(a);
    }
}

contract OverloadDispatch is PlainTurn, OtherTurn, MoreTurn {
    function pick(address payable a) internal {
        mark(5, uint160(address(a)));
    }

    function turn(uint256 a) internal override(PlainTurn, OtherTurn, MoreTurn) {
        mark(6, a);
    }

    // solc binds `pick` to the inherited `pick(address)`, listed after `pick(address payable)`.
    function chosen(uint256 a) external returns (uint256) {
        pick(address(uint160(a)));
        return trail;
    }

    // The base's call runs the override above; the qualified one runs `PlainTurn.turn`.
    function overridden(uint256 a) external returns (uint256) {
        callsFromBase(a);
        PlainTurn.turn(a);
        return trail;
    }

    // `super.turn` inside `MoreTurn` names `PlainTurn.turn` and runs `OtherTurn.turn`.
    function nextInOrder(uint256 a) external returns (uint256) {
        super.turn(a);
        return trail;
    }
}
