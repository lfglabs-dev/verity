// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;
import "./LegacyConstantInitializers.sol";

library LegacyArithmeticHelpers {
    /// The helper boundary must preserve the selected arithmetic default.
    function add(uint8 x, uint8 y) internal pure returns (uint8) {
        return x + y;
    }

    function nested(uint8 x, uint8 y) internal pure returns (uint8) {
        return add(x, y);
    }

    function divide(uint256 x, uint256 y) internal pure returns (uint256) {
        return x / y;
    }
}

contract LegacyArithmetic {
    uint256 private stored;
    uint256 private constant QUOTIENT = uint256(10) / (uint256(1) << 256);

    function widenedLiterals() external pure returns (uint256, uint256, uint256) {
        return (uint256(uint8(256)), uint256(uint8(-1)), LegacyConstantInitializers.IN_RANGE);
    }

    function localConstant() external pure returns (uint256) {
        return QUOTIENT;
    }

    function qualifiedConstant() external pure returns (uint256) {
        return LegacyConstantInitializers.QUOTIENT;
    }

    function indirectConstant() external pure returns (uint256) {
        return LegacyConstantInitializers.ALIAS;
    }

    /// Exercise wide and narrow arithmetic in the same root.
    function arithmetic(uint256 x, uint256 y) external pure
        returns (uint256, uint256, uint256, uint8, uint16, uint128)
    {
        return (x + y, x - y, x * y, uint8(x) + uint8(y),
            uint16(x) - uint16(y), uint128(x) * uint128(y));
    }

    function helper(uint256 x, uint256 y) external pure returns (uint256) {
        return uint256(LegacyArithmeticHelpers.nested(uint8(x), uint8(y)));
    }

    function wrapThenCheck(uint256 x, uint256 y) external pure returns (uint256) {
        uint256 sum = x + y;
        require(sum >= x, "overflow");
        return sum;
    }

    function scalarAbi(uint8 x, bool flag, address recipient) external pure
        returns (uint256, bool, address)
    {
        return (uint256(x), flag, recipient);
    }

    function division(uint256 x, uint256 y) external pure returns (uint256) {
        return x / y;
    }

    function helperDivision(uint256 x, uint256 y) external pure returns (uint256) {
        return LegacyArithmeticHelpers.divide(x, y);
    }

    function modulo(uint256 x, uint256 y) external pure returns (uint256) {
        return x % y;
    }

    function assertion(uint256 x, uint256 y) external pure returns (uint256) {
        assert(x >= y);
        return x;
    }

    function mutation(uint256 x, uint256) external returns (uint256) {
        stored = x;
        return stored;
    }

    function payableMutation(uint256 x, uint256) external payable returns (uint256) {
        stored = x;
        return stored;
    }

    modifier nonzero(uint256 x) {
        require(x != 0, "zero");
        _;
    }

    function modifiedMutation(uint256 x, uint256) external nonzero(x) returns (uint256) {
        stored = x;
        return stored;
    }

    modifier assertNonzero(uint256 x) {
        assert(x != 0);
        _;
    }

    function modifierAssertion(uint256 x, uint256) external assertNonzero(x) returns (uint256) {
        stored = x;
        return stored;
    }

    modifier divideBy(uint256 x) {
        stored = 12 / x;
        _;
    }

    function modifierDivision(uint256 x, uint256) external divideBy(x) returns (uint256) {
        stored = x;
        return stored;
    }

    function fixedBytesConversion(uint256 x, uint256) external pure returns (bytes32) {
        return bytes32(x);
    }

    function gasLeft(uint256, uint256) external view returns (uint256) {
        return gasleft();
    }

    modifier checkGasLeft() {
        require(gasleft() > 0);
        _;
    }

    function modifierGasLeft(uint256 x, uint256) external checkGasLeft returns (uint256) {
        stored = x;
        return stored;
    }
}
