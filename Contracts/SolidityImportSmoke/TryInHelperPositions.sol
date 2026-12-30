// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ITryPositionCallee {
    function word(uint256 x) external returns (uint256);
}

/// Where a helper with an external `try` may be called, and what may surround its body (#3265):
/// tuples, operands of `&&` and `||`, a conditional expression, an assignment, a modifier whose
/// body has the `try`, and helpers with two results or none. The callee can call `poke` back.
contract TryInHelperPositions {
    uint256 private total;
    uint256 private seen;
    uint256 private tail;

    modifier tried(address t, uint256 x) {
        try ITryPositionCallee(t).word(x) returns (uint256 v) {
            seen += v % 1000;
        } catch {
            seen += 1;
        }
        _;
        tail += 4;
    }

    function _run(address t, uint256 x) internal returns (bool) {
        try ITryPositionCallee(t).word(x) {
            return true;
        } catch {
            return false;
        }
    }

    function _pair(address t, uint256 x) internal returns (bool, uint256) {
        seen += 1;
        try ITryPositionCallee(t).word(x) returns (uint256 v) {
            return (true, v);
        } catch (bytes memory data) {
            return (false, data.length);
        }
    }

    function _nothing(address t, uint256 x) internal {
        try ITryPositionCallee(t).word(x) {
            return;
        } catch {
            seen += 1;
        }
        tail += 5;
    }

    function _modified(address t, uint256 x) internal tried(t, x) returns (uint256) {
        total += 2;
        return total;
    }

    function pair(address t, uint256 x) external returns (uint256) {
        (bool ok, uint256 v) = _pair(t, x);
        if (ok) tail = 1;
        return v % 1000 + total;
    }

    function tuple(address t, uint256 x) external returns (uint256) {
        (bool ok, uint256 v) = (_run(t, x), x);
        total += ok ? v : 1;
        return total;
    }

    function returned(address t, uint256 x) external returns (bool, uint256) {
        return (_run(t, x), x);
    }

    function first(address t, uint256 x) external returns (bool) {
        bool both = _run(t, x) && total == 77;
        seen = 2;
        return both;
    }

    function second(address t, uint256 x) external returns (bool) {
        return total != 77 && _run(t, x);
    }

    function either(address t, uint256 x) external returns (bool) {
        return _run(t, x) || _run(t, x + 1);
    }

    function chosen(address t, uint256 x) external returns (uint256) {
        return _run(t, x) ? total + 1 : seen + 2;
    }

    function assigned(address t, uint256 x) external {
        bool ok;
        ok = _run(t, x);
        if (!ok) revert("refused");
        tail = total;
    }

    function nothing(address t, uint256 x) external returns (uint256) {
        _nothing(t, x);
        return total + tail;
    }

    function modified(address t, uint256 x) external returns (uint256) {
        uint256 r = _modified(t, x);
        return r + tail + seen;
    }

    /// Callbacks.
    function poke(uint256 value) external {
        total = value;
    }

    function refuse() external {
        total = 1;
        revert("refused inside");
    }
}
