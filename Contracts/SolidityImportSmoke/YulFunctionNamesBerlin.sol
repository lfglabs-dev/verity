// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Before London `basefee` and before Paris `prevrandao` are no builtins (#3333).
contract YulFunctionNamesBerlin {
    function feeNames(uint256 x) external pure returns (uint256 r, uint256 s) {
        assembly {
            function basefee() -> f { f := 7 }
            function prevrandao() -> f { f := 13 }
            r := add(basefee(), x)
            s := xor(prevrandao(), x)
        }
    }

    function basefeeWithArgument(uint256 x) external pure returns (uint256 r) {
        assembly {
            function basefee(t) -> f { f := mul(t, 5) }
            r := basefee(x)
        }
    }
}
