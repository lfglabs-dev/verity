// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// (e) Two structs with the same name and the same member names in different scopes, packed
/// differently. `LibPacked.Pair` puts `lo` and `hi` in one word; `LibWide.Pair` gives `lo` a
/// whole word and puts `hi` in the next one.
library LibPacked {
    struct Pair {
        uint128 lo;
        uint128 hi;
    }
}

library LibWide {
    struct Pair {
        uint256 lo;
        uint128 hi;
    }
}

contract Shadowed {
    LibPacked.Pair internal packed;
    LibWide.Pair internal wide;

    function wideHi() external view returns (uint128) {
        return wide.hi;
    }

    function packedHi() external view returns (uint128) {
        return packed.hi;
    }
}
