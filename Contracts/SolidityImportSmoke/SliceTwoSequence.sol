// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28;

contract SliceTwo {
    /// abi.decode(blob, (bytes, bytes)) as calldata views, without reverting on malformed input.
    function _slice2(bytes calldata blob) private pure returns (bool ok, bytes calldata a, bytes calldata b) {
        assembly ("memory-safe") {
            let base := blob.offset
            let len := blob.length
            ok := iszero(lt(len, 0x40))
            let lim := sub(len, 0x20)
            let o0 := mul(ok, calldataload(base))
            ok := and(ok, iszero(gt(o0, lim)))
            o0 := mul(ok, o0)
            let l0 := calldataload(add(base, o0))
            ok := and(ok, iszero(gt(l0, sub(lim, o0))))
            let o1 := mul(ok, calldataload(add(base, 0x20)))
            ok := and(ok, iszero(gt(o1, lim)))
            o1 := mul(ok, o1)
            let l1 := calldataload(add(base, o1))
            ok := and(ok, iszero(gt(l1, sub(lim, o1))))
            a.offset := add(add(base, o0), 0x20)
            a.length := mul(ok, l0)
            b.offset := add(add(base, o1), 0x20)
            b.length := mul(ok, l1)
        }
    }

    function lengths(bytes calldata blob) external pure returns (bool, uint256, uint256) {
        (bool ok, bytes calldata a, bytes calldata b) = _slice2(blob);
        return (ok, a.length, b.length);
    }
}
