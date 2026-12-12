// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// A root flat `S memory` parameter: the helper writes a member, and the root then reads the
// updated value. solc passes the memory struct by reference, so `rootWrite(P(19, 4))` returns
// `5 + 7 = 12`. `rootRead` is the read-only control (no helper writes the parameter), and the
// storage-copy control lives in `MutableFlatMemorySlice.sol` (`writeStorageCopy`).
contract RootMutableSlice {
    struct P {
        uint256 a;
        uint256 b;
    }

    uint256 private total;

    function setA(P memory p) internal pure returns (uint256) {
        p.a = 5;
        return 7;
    }

    /// The helper writes the parameter; the root reads the updated member afterwards.
    function rootWrite(P memory p) external returns (uint256) {
        uint256 r = setA(p);
        total = p.a + r;
        return total;
    }

    /// The mutable path reads a member it did not overwrite: `p.a + r + p.b`, so a
    /// misinitialized `b` on that path shows up here (`(19, 4) -> 16`, `(19, 9) -> 21`).
    function rootWriteB(P memory p) external returns (uint256) {
        uint256 r = setA(p);
        total = p.a + r + p.b;
        return total;
    }

    /// Read-only control: no reachable function writes the parameter.
    function rootRead(P memory p) external pure returns (uint256) {
        return p.a + p.b;
    }

    function read() external view returns (uint256) {
        return total;
    }
}
