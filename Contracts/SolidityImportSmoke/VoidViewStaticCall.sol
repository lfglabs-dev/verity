// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

interface IChecker {
    function checkView(bytes32 handle, uint8 kind) external view;
    function checkPure(uint256 value) external pure;
}

/// Typed external calls to `view` and `pure` interface functions with no return values,
/// both directly as statements, inside an inlined internal helper, and in `try/catch`.
contract VoidViewStaticCall {
    address public checker;

    function _validate(bytes32 handle, uint8 kind) internal view {
        IChecker(checker).checkView(handle, kind);
    }

    function directView(bytes32 handle, uint8 kind) external view returns (uint256) {
        IChecker(checker).checkView(handle, kind);
        return 1;
    }

    function directPure(uint256 value) external view returns (uint256) {
        IChecker(checker).checkPure(value);
        return value;
    }

    function viaHelper(bytes32 handle, uint8 kind) external view returns (uint256) {
        _validate(handle, kind);
        return 2;
    }

    function tryView(bytes32 handle, uint8 kind) external view returns (uint256) {
        try IChecker(checker).checkView(handle, kind) {
            return 1;
        } catch {
            return 0;
        }
    }
}
