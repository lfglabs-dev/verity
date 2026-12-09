// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The physical copy control: `calldatacopy(0, 1, 32)` moves bytes 1..32 of the payload to memory
/// and returns them, so bytes 1–3, byte 4 and EOF are all observable.
contract CalldataCopy {
    fallback() external payable {
        assembly {
            calldatacopy(0, 1, 32)
            return(0, 32)
        }
    }
}
