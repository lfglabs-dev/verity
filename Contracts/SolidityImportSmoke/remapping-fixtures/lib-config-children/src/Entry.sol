// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {X} from "src/sub/X.sol";

contract Entry {
    function value() external pure returns (uint256) {
        return X.depValue();
    }
}
