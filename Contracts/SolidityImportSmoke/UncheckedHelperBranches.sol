// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IUncheckedBranchCallee {
    function word(uint256 x) external returns (uint256);
}

/// Arithmetic mode of the branches of an internal helper, when one branch returns (#3300).
///
/// `...Lost`: the `if` or `try` is inside `unchecked`. The first branch falls through, past the end
/// of the block; the second one is still inside the block, so its subtraction wraps, and the
/// statement after the block is checked.
/// `...Leak`: the first branch returns from its own `unchecked` block; the second branch is outside
/// it, so its subtraction is checked.
/// The `if` forms take the first branch for the account `0x77`. The callee can call `poke` back.
contract UncheckedHelperBranches {
    struct Point {
        uint256 a;
        uint256 b;
    }

    uint256 private total;
    uint256 private seen;
    uint256 private tail;

    function _voidTryLost(address t, uint256 x) internal {
        unchecked {
            try IUncheckedBranchCallee(t).word(x) {
                seen = 1;
            } catch {
                tail = x - 100;
                return;
            }
        }
        seen += 5;
    }

    function _voidIfLost(address t, uint256 x) internal {
        unchecked {
            if (t == address(0x77)) {
                seen = 1;
            } else {
                tail = x - 100;
                return;
            }
        }
        tail = x - 200;
    }

    function _nestedLost(address t, uint256 x) internal {
        unchecked {
            {
                if (t != address(0x77)) {
                    if (x > 1000) {
                        seen = 1;
                    } else {
                        tail = x - 100;
                        return;
                    }
                } else {
                    total = x - 150;
                }
            }
            seen = x - 120;
        }
        tail = x - 200;
    }

    function _pairIfLost(address t, uint256 x) internal returns (uint256, uint256) {
        unchecked {
            if (t == address(0x77)) {
                seen = 1;
            } else {
                return (x - 100, 1);
            }
        }
        return (x - 200, 2);
    }

    function _pairTryLost(address t, uint256 x) internal returns (uint256, uint256) {
        unchecked {
            try IUncheckedBranchCallee(t).word(x) {
                seen = 1;
            } catch {
                return (x - 100, 1);
            }
        }
        try IUncheckedBranchCallee(t).word(x) returns (uint256 v) {
            return (v % 1000, 2);
        } catch {
            return (x - 200, 3);
        }
    }

    function _pointIfLost(address t, uint256 x) internal returns (Point memory) {
        unchecked {
            if (t == address(0x77)) {
                seen = 1;
            } else {
                return Point(x - 100, 1);
            }
        }
        return Point(x - 200, 2);
    }

    /// The last statement is a `try` whose clauses all return a memory struct.
    function _pointTryLost(address t, uint256 x) internal returns (Point memory) {
        unchecked {
            try IUncheckedBranchCallee(t).word(x) {
                seen = 1;
            } catch {
                return Point(x - 100, 1);
            }
        }
        try IUncheckedBranchCallee(t).word(x) returns (uint256 v) {
            return Point(v % 1000, total);
        } catch {
            return Point(x - 200, 3);
        }
    }

    function _wordsIfLost(address t, uint256 x) internal returns (uint256[] memory a) {
        a = new uint256[](2);
        unchecked {
            if (t == address(0x77)) {
                a[0] = 1;
            } else {
                a[1] = x - 100;
                return a;
            }
        }
        a[1] = x - 200;
    }

    function _voidIfLeak(address t, uint256 x) internal {
        if (t == address(0x77)) {
            unchecked {
                tail = x - 100;
                return;
            }
        } else {
            seen = x - 50;
        }
        tail = x - 40;
    }

    function _voidTryLeak(address t, uint256 x) internal {
        try IUncheckedBranchCallee(t).word(x) {
            unchecked {
                tail = x - 100;
                return;
            }
        } catch {
            seen = x - 50;
        }
        tail = x - 40;
    }

    function _nestedLeak(address t, uint256 x) internal {
        if (x < 1000) {
            if (t == address(0x77)) {
                unchecked {
                    tail = x - 100;
                    return;
                }
            }
            seen = x - 50;
        }
        tail = x - 40;
    }

    function _pairIfLeak(address t, uint256 x) internal returns (uint256, uint256) {
        if (t == address(0x77)) {
            unchecked {
                return (x - 100, 1);
            }
        }
        return (x - 200, 2);
    }

    function _pairTryLeak(address t, uint256 x) internal returns (uint256, uint256) {
        try IUncheckedBranchCallee(t).word(x) returns (uint256 v) {
            unchecked {
                return (x - 100, v % 1000);
            }
        } catch {
            return (x - 200, 2);
        }
    }

    function _pointIfLeak(address t, uint256 x) internal returns (Point memory) {
        if (t == address(0x77)) {
            unchecked {
                return Point(x - 100, 1);
            }
        }
        return Point(x - 200, 2);
    }

    function _pointTryLeak(address t, uint256 x) internal returns (Point memory) {
        try IUncheckedBranchCallee(t).word(x) returns (uint256 v) {
            unchecked {
                return Point(x - 100, v % 1000);
            }
        } catch {
            return Point(x - 200, 2);
        }
    }

    function voidTryLost(address t, uint256 x) external {
        _voidTryLost(t, x);
    }

    function voidIfLost(address t, uint256 x) external {
        _voidIfLost(t, x);
    }

    function nestedLost(address t, uint256 x) external {
        _nestedLost(t, x);
    }

    function pairIfLost(address t, uint256 x) external returns (uint256, uint256) {
        (uint256 a, uint256 b) = _pairIfLost(t, x);
        return (a, b);
    }

    function pairTryLost(address t, uint256 x) external returns (uint256, uint256) {
        (uint256 a, uint256 b) = _pairTryLost(t, x);
        return (a, b);
    }

    function pointIfLost(address t, uint256 x) external returns (uint256, uint256) {
        Point memory p = _pointIfLost(t, x);
        return (p.a, p.b);
    }

    function pointTryLost(address t, uint256 x) external returns (uint256, uint256) {
        Point memory p = _pointTryLost(t, x);
        return (p.a, p.b);
    }

    function wordsIfLost(address t, uint256 x) external returns (uint256, uint256) {
        uint256[] memory a = _wordsIfLost(t, x);
        seen = 2;
        return (a[0], a[1]);
    }

    function voidIfLeak(address t, uint256 x) external {
        _voidIfLeak(t, x);
    }

    function voidTryLeak(address t, uint256 x) external {
        _voidTryLeak(t, x);
    }

    function nestedLeak(address t, uint256 x) external {
        _nestedLeak(t, x);
    }

    function pairIfLeak(address t, uint256 x) external returns (uint256, uint256) {
        (uint256 a, uint256 b) = _pairIfLeak(t, x);
        seen = 2;
        return (a, b);
    }

    function pairTryLeak(address t, uint256 x) external returns (uint256, uint256) {
        (uint256 a, uint256 b) = _pairTryLeak(t, x);
        return (a, b);
    }

    function pointIfLeak(address t, uint256 x) external returns (uint256, uint256) {
        Point memory p = _pointIfLeak(t, x);
        seen = 2;
        return (p.a, p.b);
    }

    function pointTryLeak(address t, uint256 x) external returns (uint256, uint256) {
        Point memory p = _pointTryLeak(t, x);
        return (p.a, p.b);
    }

    function poke(uint256 value) external {
        total = value;
    }

    function refuse() external {
        total = 1;
        revert("refused");
    }
}
