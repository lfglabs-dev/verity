// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Single-slot `SequenceFixture` exercising stateful internal helper calls in arithmetic
/// binary operations and multi-argument helper calls (#3050) for mutation testing.
contract SequenceFixture {
    uint256 internal constant FACTOR = 100;
    uint256 stored;

    function _stepAdd(uint256 by) internal returns (uint256) {
        stored = stored + by;
        return stored;
    }

    function _ceilDiv(uint256 x, uint256 y) internal pure returns (uint256 z) {
        unchecked {
            z = x != 0 ? ((x - 1) / y) + 1 : 0;
        }
    }

    function _combine(uint256 a, uint256 b) internal pure returns (uint256) {
        return a * 1000 + b;
    }

    function change(uint256 x) external {
        uint256 mode = x % 6;
        uint256 val = (x / 6) % 1000 + 3;
        if (stored == 0) {
            stored = 3;
        }
        if (mode == 0) {
            stored = (stored * _stepAdd(10)) % 100_000;
        } else if (mode == 1) {
            stored = (_stepAdd(7) * stored) % 100_000;
        } else if (mode == 2) {
            stored = ((val * FACTOR) / _stepAdd(1)) % 100_000;
        } else if (mode == 3) {
            stored = _ceilDiv(val * _stepAdd(2), FACTOR) % 100_000;
        } else if (mode == 4) {
            stored = _combine(stored, _stepAdd(5)) % 100_000;
        } else {
            unchecked {
                stored = (_stepAdd(11) - _stepAdd(3)) % 100_000;
            }
        }
    }

    function fail() external {
        stored = 77;
        require(stored < 1, "rollback stateful binary write");
    }

    function read() external view returns (uint256) {
        return stored;
    }
}
