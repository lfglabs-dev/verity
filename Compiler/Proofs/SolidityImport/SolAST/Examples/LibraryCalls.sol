// SPDX-License-Identifier: MIT
pragma solidity 0.8.35;

/// (d) A free function.
function clampTo(uint256 x, uint256 hi) pure returns (uint256) {
    return x < hi ? x : hi;
}

/// A `Math`-style library of internal functions.
library MathLib {
    /// (b) Called as `MathLib.min(a, b)`.
    function min(uint256 a, uint256 b) internal pure returns (uint256) {
        return a < b ? a : b;
    }

    /// (c) Called through `using MathLib for uint256` as `a.addCapped(b)`;
    /// calls the free function (transitive inclusion).
    function addCapped(uint256 a, uint256 b) internal pure returns (uint256) {
        return clampTo(a + b, 1000);
    }
}

/// A library with a public function: calling it is a `DELEGATECALL`.
library ExternalLib {
    function triple(uint256 x) external pure returns (uint256) {
        return 3 * x;
    }
}

contract LibraryUser {
    using MathLib for uint256;

    uint256 public total;

    function deposit(uint256 amount) external {
        uint256 capped = MathLib.min(amount, 500);
        total = total.addCapped(capped);
    }

    function clampedTotal(uint256 hi) external view returns (uint256) {
        return clampTo(total, hi);
    }

    /// Stays assumed (`unresolvedInternalCall`): the callee is a function-type value.
    function viaPointer(uint256 x) external view returns (uint256) {
        function(uint256, uint256) pure returns (uint256) pick = MathLib.min;
        return pick(x, total);
    }

    /// Stays assumed (`externalCall`): a public library function is a `DELEGATECALL`.
    function viaDelegatecall(uint256 x) external pure returns (uint256) {
        return ExternalLib.triple(x);
    }
}
