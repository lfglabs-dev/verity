// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Generic inline-assembly `returndatacopy` + `revert` and `bytes memory` copy shapes.
contract YulReturndataCopyFixture {
    uint256 private calls;
    function scratchPrefixedDelegateRevert(address t, bytes memory p) external {
        calls += 1;
        assembly {
            let ok := delegatecall(gas(), t, add(p, 0x20), mload(p), 0, 0)
            mstore(0x00, ok) mstore(0x20, returndatasize())
            returndatacopy(0x40, 0, returndatasize()) revert(0, add(returndatasize(), 0x40))
        }
    }
    function freePtrPrefixedDelegateRevert(address t, bytes memory p) external {
        calls += 1;
        assembly ("memory-safe") {
            let ok := delegatecall(gas(), t, add(p, 0x20), mload(p), 0, 0)
            let ptr := mload(0x40) mstore(ptr, ok) mstore(add(ptr, 0x20), returndatasize())
            returndatacopy(add(ptr, 0x40), 0, returndatasize()) revert(ptr, add(returndatasize(), 0x40))
        }
    }
    function freePtrBumpedRevert(address t, bytes memory p, uint8 mode) external {
        calls += 1;
        assembly ("memory-safe") {
            let ok := staticcall(gas(), t, add(p, 0x20), mload(p), 0, 0)
            let ptr := mload(0x40) let rd := returndatasize()
            mstore(ptr, ok) mstore(add(ptr, 0x20), rd)
            switch mode
            case 0 { returndatacopy(add(ptr, 0x40), 0, rd) revert(ptr, add(rd, 0x40)) }
            case 1 { mstore(0x40, add(ptr, and(add(rd, 0x5f), not(0x1f)))) returndatacopy(add(ptr, 0x40), 0, rd) revert(ptr, add(rd, 0x40)) }
            default { returndatacopy(add(ptr, 0x40), 0, rd) mstore(0x40, add(ptr, add(rd, 0x40))) revert(ptr, add(rd, 0x40)) }
        }
    }
    function windowRevert(address t, bytes memory p, uint256 src, uint256 len, bool scratch) external view {
        assembly {
            let ok := staticcall(gas(), t, add(p, 0x20), mload(p), 0, 0)
            if scratch { mstore(0x00, ok) returndatacopy(0x20, src, len) revert(0, add(len, 0x20)) }
            let ptr := mload(0x40) mstore(ptr, ok)
            returndatacopy(add(ptr, 0x20), src, len) revert(ptr, add(len, 0x20))
        }
    }
    function conditionalRevert(address t, bytes memory p, bool fail) external returns (bool ok) {
        calls += 1;
        assembly ("memory-safe") {
            ok := call(gas(), t, 0, add(p, 0x20), mload(p), 0, 0)
            let ptr := mload(0x40) mstore(ptr, ok)
            if fail { returndatacopy(add(ptr, 0x20), 0, returndatasize()) revert(ptr, add(returndatasize(), 0x20)) }
        }
    }
    function copyBumpFirstDirect(address t, bytes memory p) external returns (bool ok, bytes memory ret) {
        calls += 1;
        assembly { ok := call(gas(), t, 0, add(p, 0x20), mload(p), 0, 0) }
        assembly ("memory-safe") {
            ret := mload(0x40) mstore(0x40, add(ret, add(returndatasize(), 0x20)))
            mstore(ret, returndatasize()) returndatacopy(add(ret, 0x20), 0, returndatasize())
        }
    }
    function copyBumpFirstTemp(address t, bytes memory p) external returns (bool ok, bytes memory ret) {
        calls += 1;
        assembly { ok := delegatecall(gas(), t, add(p, 0x20), mload(p), 0, 0) }
        assembly ("memory-safe") {
            let ptr := mload(0x40) mstore(0x40, add(ptr, add(returndatasize(), 0x20)))
            mstore(ptr, returndatasize()) returndatacopy(add(ptr, 0x20), 0, returndatasize()) ret := ptr
        }
    }
    function copyTempAligned(address t, bytes memory p) external view returns (bool ok, bytes memory ret) {
        assembly { ok := staticcall(gas(), t, add(p, 0x20), mload(p), 0, 0) } ret = _copyAligned();
    }
    function _copyAligned() internal pure returns (bytes memory ret) {
        assembly ("memory-safe") {
            let ptr := mload(0x40) let sz := returndatasize() mstore(0x40, add(ptr, and(add(sz, 0x3f), not(0x1f))))
            mstore(ptr, sz) returndatacopy(add(ptr, 0x20), 0, sz) ret := ptr
        }
    }
    function readState() external view returns (uint256) { return calls; }
}
/// Stateless differential responder compiled by solc only (never imported).
contract EchoSliceResponder {
    constructor(uint256, bool, uint256) {}
    fallback() external { assembly { let s := calldataload(0) let f := calldataload(32) let n := calldataload(64) for { let i := 0 } lt(i, n) { i := add(i, 1) } { mstore8(i, add(s, i)) } if f { revert(0, n) } return(0, n) } }
}
