// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// Exercises Yul `revert(add(32, buf), size)` where `size` is an immutable Yul local bound via
/// `let size := mload(buf)` for a `bytes memory` buffer.
contract YulRevertBufferAlias {
    error EmptyRevert();

    function _revertWith(bytes memory payload) private pure {
        if (payload.length > 0) {
            assembly ("memory-safe") {
                let payload_size := mload(payload)
                revert(add(32, payload), payload_size)
            }
        } else {
            revert EmptyRevert();
        }
    }

    function bubble(bool ok, bytes memory payload) external pure returns (uint256) {
        if (!ok) {
            _revertWith(payload);
        }
        return 1;
    }
}
