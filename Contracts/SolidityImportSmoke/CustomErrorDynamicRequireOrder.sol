// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// `require(c, E(args))` with a `string` parameter: solc evaluates the condition first, then
// the arguments, so a condition that writes storage is seen by the arguments, and the storage
// string is encoded (read) only after both.
contract CustomErrorDynamicRequireOrder {
    error Mixed(uint256 id, string reason, address who);

    uint256 private counter;
    string private note;

    function bump() internal returns (bool) {
        counter += 1;
        note = "after";
        return counter > 5;
    }

    function requireOrder() external returns (uint256) {
        note = "before";
        require(bump(), Mixed(counter, note, msg.sender));
        return counter;
    }
}
