// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// The longest context, `src/sub/`, wins over `src/`.
import {Dep as SubDep} from "@dep/Dep.sol";

library Inner {
    function v() internal pure returns (uint256) {
        return SubDep.v();
    }
}
