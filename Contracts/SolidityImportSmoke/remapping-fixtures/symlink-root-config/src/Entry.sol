// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {Shared} from "src/sub/Shared.sol";

contract Entry {
    function value() external pure returns (uint256) {
        return Shared.depValue();
    }
}
