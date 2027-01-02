// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A non-payable `fallback()` with observable effects, beside nonpayable, payable and view roots.
/// solc guards the fallback's value like any non-payable entrypoint: a nonzero `msg.value` reverts
/// with empty data before the body runs, so no counter, event or balance change survives it.
contract NonpayableFallback {
    uint256 public hits;
    uint256 public lastSig;

    event Fell(uint256 size, bytes4 sig);
    error TooShort(uint256 size);

    function named(uint256 x) external pure returns (uint256) {
        return x;
    }

    function pay() external payable returns (uint256) {
        return msg.value;
    }

    function held() external view returns (uint256) {
        return address(this).balance;
    }

    /// Reads `msg.data` and `msg.sig` on calldata of any length, reverts with a custom error on two
    /// bytes, writes storage, emits, then returns two raw words: the length and the first word.
    fallback() external {
        uint256 size = msg.data.length;
        if (size == 2) revert TooShort(size);
        hits = hits + 1;
        lastSig = uint256(uint32(msg.sig));
        emit Fell(size, msg.sig);
        assembly {
            mstore(0, size)
            mstore(32, calldataload(0))
            return(0, 64)
        }
    }
}
