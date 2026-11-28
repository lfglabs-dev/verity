// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {A} from "oz/A.sol";

contract Entry {
    function value() external pure returns (uint256) {
        return A.ozValue();
    }
}
