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

    function assertGe(uint256 x, uint256 y) external pure returns (uint256) {
        assert(x >= y);
        return x - y;
    }

    function helperAssert(uint256 x, uint256 y) external pure returns (uint256) {
        return _checkedSum(x, y);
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
}
