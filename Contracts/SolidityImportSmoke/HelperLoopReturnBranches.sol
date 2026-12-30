// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ILoopReturnCallee {
    function word(uint256 x) external returns (uint256);
}

/// A `return` inside a loop that is itself inside a branch or a block of an internal helper: it
/// skips the statements after the branch too, and runs the code after `_;` of a modifier once.
/// The loops return at their second iteration for `x == 1` and run to their end for `x == 9`.
/// The `if` forms skip the loop for the account `0x77`. The callee can call `poke` back.
contract HelperLoopReturnBranches {
    uint256 private total;
    uint256 private seen;
    uint256 private tail;

    modifier counted() {
        _;
        total += 3;
    }

    function _tryLoop(address t, uint256 x) internal {
        try ILoopReturnCallee(t).word(x) {
            for (uint256 i = 0; i < 3; i++) {
                if (i == x) return;
                seen += 1;
            }
        } catch {
            seen += 50;
        }
        tail += 5;
    }

    function _ifLoop(address t, uint256 x) internal {
        if (t != address(0x77)) {
            for (uint256 i = 0; i < 3; i++) {
                if (i == x) return;
                seen += 1;
            }
            seen += 10;
        }
        tail += 5;
    }

    function _blockLoop(uint256 x) internal {
        unchecked {
            for (uint256 i = 0; i < 3; i++) {
                if (i == x) return;
                seen += 1;
            }
        }
        tail += 5;
    }

    function _whileLoop(address t, uint256 x) internal {
        if (t != address(0x77)) {
            uint256 i = 0;
            while (i < 3) {
                if (i == x) return;
                seen += 1;
                i++;
            }
        }
        tail += 5;
    }

    function _pairLoop(address t, uint256 x) internal returns (uint256, uint256) {
        if (t != address(0x77)) {
            for (uint256 i = 0; i < 3; i++) {
                if (i == x) return (i, 7);
                seen += 1;
            }
        }
        return (x, 9);
    }

    function _modifiedLoop(address t, uint256 x) internal counted {
        if (t != address(0x77)) {
            for (uint256 i = 0; i < 3; i++) {
                if (i == x) return;
                seen += 1;
            }
        }
        tail += 5;
    }

    function _revertingLoop(address t, uint256 x) internal counted {
        if (t != address(0x77)) {
            for (uint256 i = 0; i < 3; i++) {
                if (i == x) return;
                seen += 1;
            }
            revert("loop ended");
        }
        tail += 5;
    }

    function tryLoop(address t, uint256 x) external {
        _tryLoop(t, x);
    }

    function ifLoop(address t, uint256 x) external {
        _ifLoop(t, x);
    }

    function blockLoop(address, uint256 x) external {
        _blockLoop(x);
    }

    function whileLoop(address t, uint256 x) external {
        _whileLoop(t, x);
    }

    function pairLoop(address t, uint256 x) external returns (uint256, uint256) {
        (uint256 a, uint256 b) = _pairLoop(t, x);
        return (a, b);
    }

    function modifiedLoop(address t, uint256 x) external {
        _modifiedLoop(t, x);
    }

    function revertingLoop(address t, uint256 x) external {
        _revertingLoop(t, x);
    }

    function poke(uint256 value) external {
        total = value;
    }

    function refuse() external {
        total = 1;
        revert("refused");
    }
}
