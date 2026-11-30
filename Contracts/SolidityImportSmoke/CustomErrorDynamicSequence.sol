// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// Custom errors with `string` and `bytes` parameters: the declaration's selector followed by
// `abi.encode(args)`, for arguments from calldata, memory, storage, literals and computed
// buffers, beside scalar parameters, through `require`, an internal helper and a modifier.
// `corrupted` is installed with an invalid short-form length word (`Panic(0x22)` when read).
contract CustomErrorDynamicFixture {
    error InvalidMessage(string message);
    error InvalidData(bytes data);
    error Mixed(uint256 id, string reason, address who);
    error Two(string a, bytes b);
    error Narrow(uint8 tag, bytes data, bool flag);

    uint256 private saved;
    string private note;
    bytes private blob;
    string private corrupted;

    // The reported shape: a root `string calldata` argument.
    function setMessage(string calldata message) external returns (uint256) {
        saved += 1;
        if (bytes(message).length == 0) {
            revert InvalidMessage(message);
        }
        saved = bytes(message).length;
        return saved;
    }

    function rejectCalldata(string calldata message) external {
        saved += 2;
        revert InvalidMessage(message);
    }

    function rejectBytes(bytes calldata data) external {
        saved += 3;
        revert InvalidData(data);
    }

    function rejectMemory(string memory message) external {
        saved += 4;
        revert InvalidMessage(message);
    }

    function store(string calldata s, bytes calldata b) external {
        note = s;
        blob = b;
        saved += 1;
    }

    function rejectStorage(uint256 which) external view {
        if (which % 2 == 0) {
            revert InvalidMessage(note);
        }
        revert InvalidData(blob);
    }

    function rejectCorrupt() external view {
        revert InvalidMessage(corrupted);
    }

    function rejectLiteral(uint256 which) external pure {
        if (which == 0) {
            revert InvalidMessage("");
        }
        if (which == 1) {
            revert InvalidMessage("a");
        }
        if (which == 2) {
            revert InvalidMessage("a reason of thirty-one bytes!!!");
        }
        if (which == 3) {
            revert InvalidMessage("a reason of thirty-two bytes!!!!");
        }
        if (which == 4) {
            revert InvalidMessage("a reason of thirty-three bytes!!!");
        }
        revert InvalidData(hex"00ff");
    }

    function rejectConcat(string calldata a) external pure {
        revert InvalidMessage(string.concat(a, "!"));
    }

    function rejectPacked(uint256 x, address y) external pure {
        revert InvalidData(abi.encodePacked(x, y));
    }

    function rejectMixed(uint256 id, string calldata reason) external {
        saved = id;
        revert Mixed(id, reason, msg.sender);
    }

    // A checked scalar argument before a storage string: the division runs first, the
    // storage read (and its `Panic(0x22)`) only while encoding.
    function rejectOrder(uint256 x, uint256 which) external view {
        if (which % 2 == 0) {
            revert Mixed(100 / x, corrupted, msg.sender);
        }
        revert Mixed(100 / x, note, msg.sender);
    }

    function rejectTwo(string calldata a, bytes calldata b) external pure {
        revert Two(a, b);
    }

    function rejectNarrow(uint8 tag, bytes calldata b, bool flag) external pure {
        revert Narrow(tag, b, flag);
    }

    function requireMessage(bool ok, string calldata message) external returns (uint256) {
        saved += 1;
        require(ok, InvalidMessage(message));
        return saved;
    }

    // The storage strings are read only when the condition is false.
    function requireStorage(bool ok, uint256 which) external view returns (uint256) {
        if (which % 2 == 0) {
            require(ok, InvalidMessage(corrupted));
        }
        require(ok, Mixed(which, note, msg.sender));
        return saved;
    }

    function fail(string memory m) internal pure {
        revert InvalidMessage(m);
    }

    function viaHelper(string calldata m) external {
        saved += 5;
        fail(m);
    }

    modifier noted(uint256 which) {
        if (which % 3 == 0) {
            revert InvalidMessage(note);
        }
        if (which % 3 == 1) {
            revert Two("modifier", blob);
        }
        _;
    }

    function viaModifier(uint256 which) external noted(which) returns (uint256) {
        saved += 1;
        return saved;
    }

    function read() external view returns (uint256) {
        return saved;
    }
}
