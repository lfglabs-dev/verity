// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// A solc-only caller of `CustomErrorDynamicFixture`: what a catching caller sees of the
// custom-error revert data. `relay` forwards raw calldata and returns the status and the
// whole return data; `catchRaw` catches through `catch (bytes memory)`; `catchTyped` has only
// `Error(string)` / `Panic(uint256)` clauses, so a custom error is re-raised unchanged.
interface ICustomErrorDynamic {
    function rejectCalldata(string calldata message) external;
    function rejectTwo(string calldata a, bytes calldata b) external pure;
}

contract CustomErrorDynamicCatcher {
    uint256 private calls;

    function relay(address target, bytes calldata data) external returns (bool, bytes memory) {
        calls += 1;
        (bool ok, bytes memory ret) = target.call(data);
        return (ok, ret);
    }

    function catchRaw(address target, string calldata message) external returns (bytes memory) {
        calls += 1;
        try ICustomErrorDynamic(target).rejectCalldata(message) {
            return "";
        } catch (bytes memory data) {
            return data;
        }
    }

    function catchTyped(address target, string calldata a, bytes calldata b) external returns (uint256) {
        calls += 1;
        try ICustomErrorDynamic(target).rejectTwo(a, b) {
            return 0;
        } catch Error(string memory) {
            return 1;
        } catch Panic(uint256 code) {
            return code;
        }
    }
}
