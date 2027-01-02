// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

struct Cell {
    uint256 v;
}

library Cells {
    // The contract declares a view `bump(Cell storage)` of its own.
    function bump(Cell storage c) internal returns (uint256) {
        unchecked {
            c.v += 7;
        }
        return c.v;
    }
}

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

    function sizeOf(bytes calldata) internal pure returns (uint256) {
        return 1;
    }

    // Another signature than `take(function (bytes memory) ...)` below.
    function take(function(bytes calldata) internal pure returns (uint256)) internal {
        mark(7, 0);
    }

    // `turn` names `MoreTurn.turn` here and runs the most derived override.
    function callsFromBase(uint256 a) internal {
        pick(address(uint160(a)));
        turn(a);
        take(sizeOf);
    }
}

contract OverloadDispatch is PlainTurn, OtherTurn, MoreTurn {
    function pick(address payable a) internal {
        mark(5, uint160(address(a)));
    }

    function turn(uint256 a) internal override(PlainTurn, OtherTurn, MoreTurn) {
        mark(6, a);
    }

    Cell internal cell;

    function bump(Cell storage c) internal view returns (uint256) {
        return c.v;
    }

    function take(function(bytes memory) internal pure returns (uint256)) internal {
        mark(8, 0);
    }

    // The library function runs and writes `cell.v`, not the view function above.
    function libraryBesideRead(uint256 a) external returns (uint256) {
        unchecked {
            cell.v = a;
            return Cells.bump(cell) + cell.v * 3 + bump(cell);
        }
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
