// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Storage `bytes` / `string` values converted to memory beside an expression that can panic: as
/// arguments of an internal helper (via-IR converts them once every argument has run, legacy each
/// at its position), as the receiver of an attached call (converted first under via-IR, last on
/// legacy) and as components of a returned tuple (both pipelines convert them last). The
/// sources are a mapping value and a member of a namespaced struct, a cast, and a state variable;
/// their header words are valid or invalid (`Panic(0x22)`).
library Attached {
    function mixed(bytes memory data, uint256 k) internal pure returns (uint256) {
        return uint256(keccak256(data)) ^ k;
    }

    function mixedText(string memory data, uint256 k) internal pure returns (uint256) {
        return uint256(keccak256(bytes(data))) ^ k;
    }

    function mixedTwo(bytes memory data, string memory b, uint256 k) internal pure returns (uint256) {
        return uint256(keccak256(data)) ^ uint256(keccak256(bytes(b))) ^ k;
    }
}

contract SequenceFixture {
    using Attached for bytes;
    using Attached for string;

    struct Layout {
        uint256 counter;
        bytes plain;
        mapping(uint256 => bytes) blobs;
        mapping(uint256 => string) names;
    }

    uint256 private gap;
    bytes private top;
    bytes private sound;

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := 0x1000
        }
    }

    function _bytesFirst(bytes memory data, uint256 k) private pure returns (uint256) {
        return uint256(keccak256(data)) ^ k;
    }

    function _bytesLast(uint256 k, bytes memory data) private pure returns (uint256) {
        return uint256(keccak256(data)) ^ k;
    }

    function _stringFirst(string memory data, uint256 k) private pure returns (uint256) {
        return uint256(keccak256(bytes(data))) ^ k;
    }

    function _twoBuffers(bytes memory a, uint256 k, string memory b) private pure returns (uint256) {
        return uint256(keccak256(a)) ^ uint256(keccak256(bytes(b))) ^ k;
    }

    function _pointer(bytes storage data, uint256 k) private view returns (uint256) {
        return data.length ^ k;
    }

    function _mapped(uint256 k, uint256 v) private view returns (bytes memory, uint256) {
        return (_layout().blobs[k], 100 / v);
    }

    function _member(uint256 v) private view returns (uint256, bytes memory, string memory, uint256) {
        return (v + 1, _layout().plain, _layout().names[v], 100 / v);
    }

    function _variable(uint256 v) private view returns (bytes memory data, uint256 q) {
        return (top, 100 / v);
    }

    function _besideFresh(uint256 v) private view returns (bytes memory, bytes memory) {
        return (_layout().blobs[1], abi.encode(100 / v, v));
    }

    /// x = c + 15 * v + 30 * h runs case c, dividing by v, over values that are empty (h = 0),
    /// have an invalid header (1), or take the short (2) or long (3) form.
    function change(uint256 x) external returns (uint256) {
        Layout storage $ = _layout();
        uint256 c = x % 15;
        uint256 v = (x / 15) % 2;
        uint256 h = (x / 30) % 4;
        _set(h);
        uint256 out;
        if (c == 0) {
            out = _bytesFirst($.blobs[1], 100 / v);
        } else if (c == 1) {
            out = _bytesFirst($.plain, 100 / v);
        } else if (c == 2) {
            out = _bytesFirst(top, 100 / v);
        } else if (c == 3) {
            out = _bytesLast(100 / v, $.blobs[1]);
        } else if (c == 4) {
            out = _stringFirst($.names[1], 100 / v);
        } else if (c == 5) {
            out = _bytesFirst(bytes($.names[1]), 100 / v);
        } else if (c == 6) {
            out = _twoBuffers($.blobs[1], 100 / v, $.names[1]);
        } else if (c == 7) {
            out = _pointer($.blobs[1], 100 / v);
        } else if (c == 8) {
            (bytes memory data, uint256 q) = _mapped(1, v);
            out = uint256(keccak256(data)) ^ q;
        } else if (c == 9) {
            (uint256 a, bytes memory data, string memory text, uint256 q) = _member(v);
            out = uint256(keccak256(data)) ^ uint256(keccak256(bytes(text))) ^ q ^ a;
        } else if (c == 10) {
            (bytes memory data, uint256 q) = _variable(v);
            out = uint256(keccak256(data)) ^ q;
        } else if (c == 11) {
            out = top.mixed(100 / v);
        } else if (c == 12) {
            out = $.names[1].mixedText(100 / v);
        } else if (c == 13) {
            // The receiver is valid: via-IR reads `names[1]` after `100 / v`, legacy before it.
            out = sound.mixedTwo($.names[1], 100 / v);
        } else {
            (bytes memory data, bytes memory fresh) = _besideFresh(v);
            out = uint256(keccak256(data)) ^ uint256(keccak256(fresh));
        }
        $.counter += 1;
        return out;
    }

    function _value(uint256 h) private pure returns (bytes memory) {
        if (h == 2) return hex"010203";
        if (h == 3) return hex"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2021";
        return "";
    }

    function _set(uint256 h) private {
        Layout storage $ = _layout();
        $.blobs[1] = _value(h);
        $.names[1] = string(_value(h));
        $.plain = _value(h);
        top = _value(h);
        sound = _value(2);
        if (h == 1) _corrupt();
    }

    /// Every case reads one of these values, so a transaction that runs this reverts.
    function _corrupt() private {
        assembly {
            sstore(1, 0x40)
            sstore(0x1001, 0x40)
            mstore(0x00, 1)
            mstore(0x20, 0x1002)
            sstore(keccak256(0x00, 0x40), 0x40)
            mstore(0x20, 0x1003)
            sstore(keccak256(0x00, 0x40), 0x40)
        }
    }

    function fail() external {
        _layout().blobs[1] = "discarded";
        revert("conversion order rollback");
    }

    function read() external view returns (uint256) {
        return _layout().counter;
    }
}
