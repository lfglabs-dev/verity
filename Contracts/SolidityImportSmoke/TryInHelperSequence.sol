// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ITryCallee {
    function word(uint256 x) external returns (uint256);
    function flag(uint256 x) external returns (bool);
    function note(uint256 x) external;
    function look(uint256 x) external view returns (uint256);
}

/// External `try` statements inside internal helpers that return a value (#3265). A `return` in a
/// clause leaves the helper, not the calling function; a clause that falls through continues the
/// helper's body, with a named result at its current value. The callee can call `poke` back, or
/// one of the reverting callbacks, whose exact revert data it bubbles.
contract TryInHelperSequence {
    error Refused(uint256 code);

    event Step(uint256 tag, uint256 info);

    uint256 private total;
    uint256 private seen;
    uint256 private tail;
    uint256 private spare;
    mapping(uint256 => uint256) private marks;

    modifier counted() {
        spare += 1;
        _;
        spare += 100;
    }

    /// Unnamed result, both clauses return.
    function _run(address t, uint256 x) internal returns (bool) {
        seen += 1;
        try ITryCallee(t).word(x) {
            return true;
        } catch {
            return false;
        }
    }

    /// Named result: some clauses return, the others fall through to the rest of the body.
    function _named(address t, uint256 x) internal returns (uint256 r) {
        r = 5;
        try ITryCallee(t).word(x) returns (uint256 v) {
            r = v;
            if (v == 7) return r + 1;
        } catch Error(string memory reason) {
            return 100 + bytes(reason).length;
        } catch Panic(uint256 code) {
            r += code;
        } catch (bytes memory data) {
            if (data.length == 0) return r;
            r = 200 + data.length;
        }
        tail += 1;
        r += 1000;
    }

    /// No clause returns: the body continues after the statement in every case.
    function _through(address t, uint256 x) internal returns (uint256 r) {
        try ITryCallee(t).note(x) {
            r = total;
        } catch {
            marks[x] += 1;
        }
        tail += 2;
        return r + marks[x];
    }

    /// An empty revert becomes a custom error; other data is re-raised by assembly.
    function _accepted(address t, uint256 x) internal returns (bool) {
        if (x != 0) {
            try ITryCallee(t).flag(x) returns (bool ok) {
                return ok;
            } catch (bytes memory reason) {
                if (reason.length == 0) {
                    revert Refused(x);
                } else {
                    assembly ("memory-safe") {
                        revert(add(32, reason), mload(reason))
                    }
                }
            }
        } else {
            return true;
        }
    }

    /// No fallback clause: any other failure is re-raised with its complete return data.
    function _errorOnly(address t, uint256 x) internal returns (uint256) {
        try ITryCallee(t).word(x) returns (uint256 v) {
            // The success clause's own revert is not caught.
            if (v == 1) revert Refused(v);
            return v;
        } catch Error(string memory) {
            return total;
        }
    }

    /// `break`, `continue` and `return` in the clauses of a `try` inside a helper loop.
    function _loop(address t, uint256 x) internal returns (uint256 acc) {
        for (uint256 i = 0; i < 3; i++) {
            try ITryCallee(t).word(x + i) returns (uint256 v) {
                if (v == 7) continue;
                acc += v % 1000;
            } catch Error(string memory) {
                break;
            } catch Panic(uint256 code) {
                return acc + code;
            } catch {
                acc += 1;
            }
            tail += 1;
        }
        acc += 500;
    }

    /// Nested `try`, with the inner statement's `return`s leaving the helper.
    function _nested(address t, uint256 x) internal returns (uint256) {
        try ITryCallee(t).word(x) returns (uint256 v) {
            try ITryCallee(t).flag(v) returns (bool ok) {
                if (ok) return 1;
            } catch {
                return 2;
            }
            tail += 1;
        } catch {
            try ITryCallee(t).look(x) returns (uint256 w) {
                return w;
            } catch {
                seen += 10;
            }
        }
        return 3 + tail;
    }

    /// The post-modifier code runs after a `return` in a clause.
    function _guarded(address t, uint256 x) internal counted returns (uint256) {
        try ITryCallee(t).word(x) returns (uint256 v) {
            return v % 1000;
        } catch {
            spare += 7;
            return spare;
        }
    }

    function _peek(address t, uint256 x) internal view returns (uint256) {
        try ITryCallee(t).look(x) returns (uint256 v) {
            return v;
        } catch {
            return total + 1;
        }
    }

    function _bump() internal returns (uint256) {
        total += 1;
        return total;
    }

    /// The argument's effects precede the call; they stay when the call fails.
    function _ordered(address t) internal returns (uint256) {
        try ITryCallee(t).word(_bump()) returns (uint256 v) {
            return v;
        } catch {
            return total;
        }
    }

    /// The argument's own failure is not caught.
    function _argument(address t, uint256 x) internal returns (bool) {
        try ITryCallee(t).word(100 / x) {
            return true;
        } catch {
            return false;
        }
    }

    function _outer(address t, uint256 x) internal returns (uint256) {
        if (_run(t, x)) return total;
        return 9;
    }

    function condition(address t, uint256 x) external returns (uint256) {
        total += 3;
        if (_run(t, x)) {
            total += 1;
        } else {
            tail += 1;
        }
        return total;
    }

    function statement(address t, uint256 x) external {
        _run(t, x);
        emit Step(1, total);
    }

    function twice(address t, uint256 x) external returns (uint256) {
        bool first = _run(t, x);
        bool second = _run(t, x + 1);
        return (first ? 1 : 0) + (second ? 2 : 0) + total;
    }

    function named(address t, uint256 x) external returns (uint256) {
        uint256 r = _named(t, x);
        emit Step(r, tail);
        return r;
    }

    function through(address t, uint256 x) external returns (uint256) {
        return _through(t, x);
    }

    function accepted(address t, uint256 x) external returns (uint256) {
        total += 1;
        require(_accepted(t, x), "refused");
        return total;
    }

    function errorOnly(address t, uint256 x) external returns (uint256) {
        total += 2;
        return _errorOnly(t, x);
    }

    function loop(address t, uint256 x) external returns (uint256) {
        return _loop(t, x);
    }

    function nested(address t, uint256 x) external returns (uint256) {
        return _nested(t, x);
    }

    function guarded(address t, uint256 x) external returns (uint256) {
        uint256 r = _guarded(t, x);
        return r + spare;
    }

    function peek(address t, uint256 x) external view returns (uint256) {
        return _peek(t, x) / 2;
    }

    function ordered(address t) external returns (uint256) {
        return _ordered(t);
    }

    function argument(address t, uint256 x) external returns (bool) {
        return _argument(t, x);
    }

    function outer(address t, uint256 x) external returns (uint256) {
        uint256 r = _outer(t, x);
        seen += r;
        return seen;
    }

    /// Callbacks.
    function poke(uint256 value) external {
        total = value;
        marks[value] += 1;
    }

    function refuse() external {
        total = 1;
        revert Refused(9);
    }

    function fail() external {
        total = 2;
        revert("callback failed");
    }

    function panics() external {
        total = 3;
        assert(false);
    }

    /// The `Error(string)` selector with an offset outside the data.
    function malformed() external {
        bytes memory data = abi.encodePacked(bytes4(0x08c379a0), uint256(0x60), uint256(2));
        assembly ("memory-safe") {
            revert(add(32, data), mload(data))
        }
    }

    /// The `Panic(uint256)` selector with half a word.
    function shortPanic() external {
        bytes memory data = abi.encodePacked(bytes4(0x4e487b71), uint128(1));
        assembly ("memory-safe") {
            revert(add(32, data), mload(data))
        }
    }
}
