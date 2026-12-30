// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ITryPostCallee {
    function word(uint256 x) external returns (uint256);
    function look(uint256 x) external view returns (uint256);
}

/// Each `...Direct` function writes its `try` in the external function; its `...Helper` twin has
/// the same `try` in an internal helper (#3265).
contract TryInHelperPostCall {
    event Seen(uint256 value);

    uint256 private total;

    function _ask(address t, uint256 x) internal returns (bool) {
        try ITryPostCallee(t).word(x) {
            return true;
        } catch {
            return false;
        }
    }

    function _askThenStore(address t, uint256 x) internal returns (bool) {
        try ITryPostCallee(t).word(x) returns (uint256 v) {
            total = v;
            return true;
        } catch {
            return false;
        }
    }

    function _askThenCount(address t, uint256 x) internal returns (bool) {
        try ITryPostCallee(t).word(x) {
            return true;
        } catch {
            total += 1;
            return false;
        }
    }

    function _look(address t, uint256 x) internal view returns (uint256) {
        try ITryPostCallee(t).look(x) returns (uint256 v) {
            return v;
        } catch {
            return 0;
        }
    }

    function _askTwice(address t, uint256 x) internal returns (bool) {
        return _ask(t, x) && _ask(t, x + 1);
    }

    function writeDirect(address t, uint256 x) external returns (bool ok) {
        try ITryPostCallee(t).word(x) {
            ok = true;
        } catch {
            ok = false;
        }
        total = x;
    }

    function writeHelper(address t, uint256 x) external returns (bool ok) {
        ok = _ask(t, x);
        total = x;
    }

    function readDirect(address t, uint256 x) external returns (uint256) {
        bool ok;
        try ITryPostCallee(t).word(x) {
            ok = true;
        } catch {
            ok = false;
        }
        return ok ? total : 0;
    }

    function readHelper(address t, uint256 x) external returns (uint256) {
        bool ok = _ask(t, x);
        return ok ? total : 0;
    }

    function logDirect(address t, uint256 x) external {
        bool ok;
        try ITryPostCallee(t).word(x) {
            ok = true;
        } catch {
            ok = false;
        }
        if (ok) emit Seen(x);
    }

    function logHelper(address t, uint256 x) external {
        bool ok = _ask(t, x);
        if (ok) emit Seen(x);
    }

    function successDirect(address t, uint256 x) external returns (bool) {
        try ITryPostCallee(t).word(x) returns (uint256 v) {
            total = v;
            return true;
        } catch {
            return false;
        }
    }

    function successHelper(address t, uint256 x) external returns (bool) {
        return _askThenStore(t, x);
    }

    function failureDirect(address t, uint256 x) external returns (bool) {
        try ITryPostCallee(t).word(x) {
            return true;
        } catch {
            total += 1;
            return false;
        }
    }

    function failureHelper(address t, uint256 x) external returns (bool) {
        return _askThenCount(t, x);
    }

    function lastDirect(address t, uint256 x) external returns (bool) {
        total = x;
        try ITryPostCallee(t).word(x) {
            return true;
        } catch {
            return false;
        }
    }

    function lastHelper(address t, uint256 x) external returns (bool) {
        total = x;
        return _ask(t, x);
    }

    function viewDirect(address t, uint256 x) external returns (uint256 r) {
        try ITryPostCallee(t).look(x) returns (uint256 v) {
            r = v;
        } catch {
            r = 0;
        }
        total = r;
    }

    function viewHelper(address t, uint256 x) external returns (uint256 r) {
        r = _look(t, x);
        total = r;
    }

    /// Two helpers deep, in a condition.
    function nestedHelper(address t, uint256 x) external {
        if (_askTwice(t, x)) total = x;
    }
}
