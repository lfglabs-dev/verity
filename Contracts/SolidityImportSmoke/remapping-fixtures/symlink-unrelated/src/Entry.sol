// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {Bar} from "src/foo/Bar.sol";

contract Entry {
    function value() external pure returns (uint256) {
        return Bar.barValue();
    }
}
