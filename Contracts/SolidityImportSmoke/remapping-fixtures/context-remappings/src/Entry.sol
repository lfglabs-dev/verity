// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {Dep} from "@dep/Dep.sol";
import {Inner} from "./sub/Inner.sol";

// Context remappings (#3265): `@dep/` is `vendor/dep2/` in `src/`, `vendor/dep3/` in
// `src/sub/`, `vendor/b/dep/` in `vendor/`, and `vendor/dep/` elsewhere.
contract Entry {
    function value() external pure returns (uint256) {
        return Dep.v() + Inner.v();
    }
}
