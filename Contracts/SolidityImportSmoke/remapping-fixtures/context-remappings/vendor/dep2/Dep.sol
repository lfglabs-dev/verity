// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// `vendor/dep2/Dep.sol` is under the context `vendor/`, so `@dep/` is `vendor/b/dep/` here.
import {X} from "@dep/X.sol";
import {Rel} from "./Rel.sol";

library Dep {
    function v() internal pure returns (uint256) {
        return 10 + X.v() + Rel.v();
    }
}
