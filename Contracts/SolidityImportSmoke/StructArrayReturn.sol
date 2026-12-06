// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

// #3030: root results of `S[] memory` struct arrays. `StructArrayReturn` is the issue's
// reproduction verbatim; the others are its unnamed and scalar-member variants.
contract StructArrayReturn {
    struct Message {
        address account;
        string message;   // also rejected with `uint256 timestamp;` instead (named return)
    }
    mapping(uint256 => Message) internal messages;

    function first(uint256 count) external view returns (Message[] memory result) {
        result = new Message[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = messages[i];
        }
    }
}

contract UnnamedStructArrayReturn {
    struct Message {
        address account;
        string message;
    }
    mapping(uint256 => Message) internal messages;

    function first(uint256 count) external view returns (Message[] memory) {
        Message[] memory result = new Message[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = messages[i];
        }
        return result;
    }
}

contract ScalarStructArrayReturn {
    struct Message {
        address account;
        uint256 timestamp;
    }
    mapping(uint256 => Message) internal messages;

    function first(uint256 count) external view returns (Message[] memory result) {
        result = new Message[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = messages[i];
        }
    }
}

contract UnnamedScalarStructArrayReturn {
    struct Message {
        address account;
        uint256 timestamp;
    }
    mapping(uint256 => Message) internal messages;

    function first(uint256 count) external view returns (Message[] memory) {
        Message[] memory result = new Message[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = messages[i];
        }
        return result;
    }
}
