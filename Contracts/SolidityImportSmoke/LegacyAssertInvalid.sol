// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

/// Minimal Solidity 0.7.6 fixture exercising `assert(cond)` -> EVM `INVALID` (`0xfe`)
/// strictly distinguished from empty `REVERT` and `Error(string)` `REVERT` (`0xfd`).
contract LegacyAssertInvalid {
    uint256 public floor;

    function _checkedSum(uint256 x, uint256 y) internal pure returns (uint256) {
        assert(x >= y);
        return x + y;
    }

    function _writeThenAssert(uint256 x) private returns (uint256) {
        floor = x;
        assert(floor >= 10);
        return floor;
    }

    function _bumpAndCheck(uint256 x) private returns (bool) {
        floor = x;
        return floor >= 10;
    }

    function assertGe(uint256 x, uint256 y) external pure returns (uint256) {
        assert(x >= y);
        return x - y;
    }

    function helperAssert(uint256 x, uint256 y) external pure returns (uint256) {
        return _checkedSum(x, y);
    }

    function helperWriteAssert(uint256 x) external returns (uint256) {
        return _writeThenAssert(x);
    }

    function requireThenAssert(uint256 x, uint256 y) external pure returns (uint256) {
        require(x > 0, "zero");
        assert(x >= y);
        return x - y;
    }

    function assertThenRequire(uint256 x, uint256 y) external pure returns (uint256) {
        assert(x >= y);
        require(y > 0);
        return x + y;
    }

    modifier assertNonzero(uint256 x) {
        assert(x != 0);
        _;
    }

    modifier assertFloorAfter() {
        _;
        assert(floor >= 10);
    }

    modifier assertHelper(uint256 x) {
        _writeThenAssert(x);
        _;
    }

    function viewAssert(uint256 x) external view returns (uint256) {
        assert(x >= floor);
        return x - floor;
    }

    function modifierAssert(uint256 x)
        external
        assertNonzero(x)
        assertFloorAfter
        returns (uint256)
    {
        floor = x;
        return floor;
    }

    function modifierHelperAssert(uint256 x)
        external
        assertHelper(x)
        returns (uint256)
    {
        return floor;
    }

    function sideEffectAssert(uint256 x) external returns (uint256) {
        assert(_bumpAndCheck(x));
        return floor;
    }

    function shortCircuitOrAssert(bool skip, uint256 x) external returns (uint256) {
        assert(skip || _bumpAndCheck(x));
        return floor;
    }

    function shortCircuitAndAssert(bool run, uint256 x) external returns (uint256) {
        assert(run && _bumpAndCheck(x));
        return floor;
    }
}
