// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// `bytes` and `string` values of mapping members of an ERC-7201 namespaced storage struct behind
/// one, two and three keys: assignment from memory, calldata and storage, reads into memory,
/// `.length`, returns, `delete`, a storage pointer kept after its key changes, short and long
/// encodings and the changes between them, and invalid header words (`Panic(0x22)`) written
/// through a second struct type laid over the same namespace.
contract SequenceFixture {
    /// @custom:storage-location erc7201:fixture.storage.MappingBytes
    struct Layout {
        uint64 head;
        uint64 tail;
        mapping(uint256 => bytes) blobs;
        mapping(bytes32 => mapping(address => string)) notes;
        mapping(uint256 => mapping(uint256 => mapping(uint256 => bytes))) deep;
        bytes plain;
        uint128 counter;
        bool flag;
    }

    /// The same namespace with the header words of `blobs` (word 1) seen as `uint256`.
    struct Shadow {
        uint256 gap;
        mapping(uint256 => uint256) headers;
    }

    // keccak256(abi.encode(uint256(keccak256("fixture.storage.MappingBytes")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant LOCATION = 0xfb08d13dbb1717594128433ae402874459a0485dd4617204b31a2b0b3aa27900;

    event Changed(uint256 selector, uint256 value);

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function _shadow() private pure returns (Shadow storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    /// Lengths 0, 1, 31 (longest short form), 32 (shortest long form), 33, 64, 65 and 100.
    function _make(uint256 v) private pure returns (bytes memory) {
        uint256 w = v * 0x0101010101010101010101010101010101010101010101010101010101010101 + 1;
        uint256 n = v % 8;
        if (n == 0) return "";
        if (n == 1) return abi.encodePacked(uint8(w));
        if (n == 2) return abi.encodePacked(uint248(w));
        if (n == 3) return abi.encodePacked(w);
        if (n == 4) return abi.encodePacked(w, uint8(w));
        if (n == 5) return abi.encodePacked(w, w ^ 7);
        if (n == 6) return abi.encodePacked(w, w ^ 7, uint8(w));
        return abi.encodePacked(w, w ^ 7, w ^ 9, uint32(w));
    }

    function change(uint256 x) external returns (uint256) {
        Layout storage $ = _layout();
        uint256 c = x % 10;
        uint256 k = (x / 10) % 3;
        uint256 v;
        unchecked {
            v = (x / 30) % 1000;
        }
        uint256 other = (k + v) % 3;
        uint256 out;
        if (c == 0) {
            $.blobs[k] = _make(v);
            out = $.blobs[k].length;
        } else if (c == 1) {
            $.notes[bytes32(uint256(k))][address(uint160(other))] = string(_make(v));
            out = bytes($.notes[bytes32(uint256(k))][address(uint160(other))]).length * 1000
                + bytes($.notes[bytes32(uint256(other))][address(uint160(k))]).length;
        } else if (c == 2) {
            if (v % 2 == 0) delete $.blobs[k];
            else delete $.notes[bytes32(uint256(k))][address(uint160(other))];
            out = $.blobs[k].length;
        } else if (c == 3) {
            // A key with a side effect; the value is evaluated first.
            $.deep[k][_next()][other] = _make(v);
            out = $.deep[k][$.head % 3][other].length * 10 + $.head;
        } else if (c == 4) {
            // Invalid: the short form with length 32, the long form with length 31. Then the empty
            // value, and one byte with stale bytes after it.
            if (v % 4 == 0) _shadow().headers[k] = 0x40;
            else if (v % 4 == 1) _shadow().headers[k] = 0x3f;
            else if (v % 4 == 2) _shadow().headers[k] = 0;
            else _shadow().headers[k] = (type(uint256).max << 8) | 2;
            out = v % 4;
        } else if (c == 5) {
            // Storage to storage, the same slot when `other == k`.
            $.blobs[k] = $.blobs[other];
            $.deep[k][other][v % 3] = $.blobs[k];
            out = $.deep[k][other][v % 3].length;
        } else if (c == 6) {
            bytes memory copy = $.blobs[k];
            string memory text = $.notes[bytes32(uint256(k))][address(uint160(other))];
            out = uint256(keccak256(copy)) ^ uint256(keccak256(bytes(text)));
            unchecked {
                out += copy.length;
            }
        } else if (c == 7) {
            // The pointer keeps the slot of the key it was taken with.
            uint256 i = k;
            bytes storage p = $.blobs[i];
            i = (k + 1) % 3;
            $.blobs[i] = _make(v);
            out = p.length * 1000 + $.blobs[i].length;
        } else if (c == 8) {
            $.plain = $.blobs[k];
            $.deep[k][k][other] = $.plain;
            out = uint256(keccak256($.deep[k][k][other]));
        } else {
            $.deep[other][k][v % 3] = msg.data;
            out = $.deep[other][k][v % 3].length;
        }
        $.counter += 1;
        emit Changed(c, out);
        return out;
    }

    function _next() private returns (uint256) {
        Layout storage $ = _layout();
        $.head += 1;
        return $.head % 3;
    }

    function _size(bytes storage data) private view returns (uint256) {
        return data.length;
    }

    function _sizeInMemory(bytes memory data) private pure returns (uint256) {
        return data.length;
    }

    /// The values as encoding, concatenation, conditional and helper operands, a byte read
    /// (`Panic(0x32)` past the length), and a key with a storage effect.
    function mix(uint256 x) external returns (uint256) {
        Layout storage $ = _layout();
        uint256 c = x % 6;
        uint256 k = (x / 6) % 3;
        uint256 v = x / 18;
        if (c == 0) {
            return uint256(keccak256(abi.encode(x, $.blobs[k], $.notes[bytes32(uint256(k))][address(uint160(v))])));
        } else if (c == 1) {
            return uint256(uint8($.blobs[k][v]));
        } else if (c == 2) {
            $.blobs[k] = bytes.concat($.blobs[k], hex"0102");
            return $.blobs[k].length;
        } else if (c == 3) {
            $.blobs[_next()] = abi.encodePacked(x, $.head);
            return $.head;
        } else if (c == 4) {
            return _size($.blobs[k]) * 1000 + _sizeInMemory($.blobs[k]);
        }
        bytes memory picked = v % 2 == 0 ? $.blobs[k] : $.blobs[(k + 1) % 3];
        return uint256(keccak256(picked));
    }

    function fail() external {
        Layout storage $ = _layout();
        $.blobs[0] = "a value longer than the thirty-one bytes of the short form";
        $.notes[bytes32(0)][address(1)] = "short";
        delete $.blobs[1];
        revert("mapping bytes rollback");
    }

    function setBlob(uint256 k, bytes calldata data) external {
        _layout().blobs[k] = data;
    }

    function setNote(bytes32 a, address b, string calldata text) external {
        _layout().notes[a][b] = text;
    }

    function blobAt(uint256 k) external view returns (bytes memory) {
        return _layout().blobs[k];
    }

    function noteAt(bytes32 a, address b) external view returns (string memory) {
        return _layout().notes[a][b];
    }

    function deepAt(uint256 a, uint256 b, uint256 d) external view returns (bytes memory) {
        return _layout().deep[a][b][d];
    }

    function read() external view returns (uint256) {
        Layout storage $ = _layout();
        uint256 acc = $.counter;
        unchecked {
            for (uint256 i = 0; i < 3; i++) {
                for (uint256 j = 0; j < 3; j++) {
                    acc = acc * 31 + bytes($.notes[bytes32(uint256(i))][address(uint160(j))]).length;
                    acc = acc * 31 + $.deep[i][j][0].length + $.deep[i][j][1].length * 3 + $.deep[i][j][2].length * 7;
                }
            }
        }
        return acc;
    }
}
