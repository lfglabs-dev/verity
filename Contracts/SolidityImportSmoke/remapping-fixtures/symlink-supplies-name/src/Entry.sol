// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {P} from "pkg/P.sol";

contract Entry {
    function value() external pure returns (uint256) {
        return P.projectValue();
    }
}
