// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {D} from "dep/D.sol";

contract Entry {
    function value() external pure returns (uint256) {
        return D.dValue();
    }
}
