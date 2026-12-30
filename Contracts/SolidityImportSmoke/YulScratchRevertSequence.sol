// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Stateful A/B/C fixture for bounded inline-assembly revert payloads built at `mload(0x40)`:
// overlapping and single-byte writes, narrow/typed operands, internal helper, empty revert, optional terminal
// `0x40` bump (before or after `mstore`), `switch`-with-default intersection, combined `keccak256`,
// storage/event rollback on revert, and memory/allocation preservation on non-reverting paths.
contract SequenceFixture {
    event Recorded(uint256 indexed tag, bytes32 digest);
    error Tagged(uint256, address, bool, bytes32);
    uint256 internal constant ERROR_STR_LEN = 0x64;
    uint256 internal constant WORD = 0x20;
    uint256 internal counter;
    bytes32 internal lastDigest;

    function _failCode(bytes5 code) internal pure {
        assembly {
            let p := mload(0x40)
            mstore(p, 0x08c379a000000000000000000000000000000000000000000000000000000000)
            mstore(add(p, 4), 32) mstore(add(p, 36), 5) mstore(add(p, 68), code)
            revert(p, 100)
        }
    }

    function _bumpAfter(bytes5 code) internal pure {
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, 0x08c379a000000000000000000000000000000000000000000000000000000000)
            mstore(add(p, 4), WORD) mstore(add(p, 36), 5) mstore(add(p, 68), code)
            mstore(0x40, add(p, 0x80)) revert(p, ERROR_STR_LEN)
        }
    }

    function change(uint256 x) external {
        uint256 c = x % 11; uint256 n = x / 11;
        bytes32 prev = lastDigest;
        counter += 1; emit Recorded(x, prev);
        bytes memory live = new bytes((n % 4) * 8 + 8);
        live[0] = bytes1(uint8((n + 5) % 256)); live[live.length - 1] = bytes1(0xa5);
        if (c == 0) {
            _failCode(n % 2 == 0 ? bytes5("E0013") : bytes5(hex"ff00010203"));
        } else if (c == 1) {
            uint256 sel = uint32(Tagged.selector);
            address who = address(uint160(n + 1)); bool flag = (n % 2 == 1);
            assembly ("memory-safe") {
                let p := mload(0x40) mstore(p, sel) mstore(add(p, 0x20), n)
                mstore(add(p, 0x40), who) mstore(add(p, 0x60), flag) mstore(add(p, 0x80), prev)
                revert(add(p, 0x1c), 0x84)
            }
        } else if (c == 2) {
            _bumpAfter(n % 2 == 0 ? bytes5("A") : bytes5(uint40(n)));
        } else if (c == 3) {
            bytes4 s4 = Tagged.selector;
            assembly {
                let p := mload(0x40) mstore(0x40, add(p, 0x40))
                mstore(p, s4) mstore(add(WORD, p), n) revert(add(p, 0x10), 0x30)
            }
        } else if (c == 4) {
            if (n % 2 == 0) { assembly { let p := mload(0x40) revert(p, 0) } }
            else { assembly ("memory-safe") { let p := mload(0x40) revert(add(p, 0x20), 0) } }
        } else if (c == 5) {
            uint256 sel = n % 3;
            assembly {
                let p := mload(0x40) mstore(p, n)
                switch sel case 0 { mstore(add(p, 0x20), 0x11) }
                case 1 { mstore(add(add(p, 0x10), 0x10), prev) }
                default { mstore(add(p, 0x20), xor(prev, n)) }
                revert(p, 0x40)
            }
        } else if (c == 6) {
            assembly {
                let p := mload(0x40) mstore(p, n) mstore(add(p, 0x20), prev)
                mstore(add(p, 0x40), keccak256(p, 0x40)) revert(add(p, 0x20), 0x40)
            }
        } else if (c == 7) {
            assembly { let p := mload(0x40) mstore(p, not(0)) if iszero(and(n, 1)) { revert(p, 0x20) } }
            bytes memory fresh = new bytes((n % 5) * 8 + 8);
            fresh[0] = bytes1(uint8(n % 256));
            lastDigest = keccak256(abi.encode(live, fresh, counter));
        } else if (c == 8) {
            if (n % 2 == 0) {
                assembly { let p := mload(0x40) mstore(p, xor(n, 0xbeef)) mstore(0x40, add(p, 0x20)) revert(p, 0x20) }
            }
            lastDigest = keccak256(abi.encode(counter, n, live));
        } else if (c == 9) {
            // Single bytes: over a written word, and the only write of the payload's last byte.
            assembly {
                let p := mload(0x40) mstore(p, prev) mstore8(p, n) mstore8(add(p, 0x20), shr(1, n))
                if and(n, 1) { revert(add(p, 1), 0x20) }
                revert(p, 0x21)
            }
        } else {
            assembly {
                let p := mload(0x40) mstore(p, n)
                if iszero(and(n, 1)) { mstore(add(p, 0x20), prev) revert(p, 0x40) }
                revert(p, 0x20)
            }
        }
    }

    function fail() external pure { _failCode("E9999"); }
    function read() external view returns (uint256, bytes32) { return (counter, lastDigest); }
}
