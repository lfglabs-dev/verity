// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// Callee whose returndata the caller chooses: calldata is the words `flag, length`;
/// the payload is `length` bytes `0xa1, 0xa2, ...`, returned when `flag == 0` and used as
/// revert data otherwise.
contract ReturndataForwardEcho {
    fallback() external {
        assembly {
            let flag := calldataload(0)
            let n := calldataload(32)
            for { let i := 0 } lt(i, n) { i := add(i, 1) } { mstore8(i, add(0xa1, i)) }
            if flag { revert(0, n) }
            return(0, n)
        }
    }
}

/// `returnReturndata` ends a call with the last call's returndata, verbatim, on the
/// compiled bytecode (`Contracts/Smoke/ReturndataForwardSmoke.lean`).
contract ReturndataForwardSmokeTest is Test, YulTestBase {
    address internal forwarder;
    address internal echo;

    function setUp() public {
        forwarder = deployCompiledVerityModule(
            "Contracts.Smoke.ReturndataForwardSmoke", "ReturndataForwardSmoke", _smokeYulDir()
        );
        echo = address(new ReturndataForwardEcho());
    }

    function _payload(uint256 length) internal pure returns (bytes memory payload) {
        payload = new bytes(length);
        for (uint256 i = 0; i < length; i++) {
            payload[i] = bytes1(uint8(0xa1 + i));
        }
    }

    function _call(string memory signature, bool calleeReverts, uint256 length)
        internal
        returns (bool ok, bytes memory data)
    {
        (ok, data) = forwarder.call(
            abi.encodeWithSignature(signature, echo, calleeReverts ? 1 : 0, length)
        );
    }

    function _assertReturns(uint256 length) internal {
        (bool ok, bytes memory data) = _call("forward(address,uint256,uint256)", false, length);
        assertTrue(ok, "forward reverted");
        assertEq(data, _payload(length), "returned bytes");
    }

    /// A successful callee's returndata is returned verbatim, whatever its length.
    function testReturnsReturndataVerbatim() public {
        _assertReturns(0);
        _assertReturns(1);
        _assertReturns(31);
        _assertReturns(33);
        _assertReturns(68);
    }

    /// The other branch bubbles a failed callee's returndata as revert data.
    function testRevertBranchBubbles() public {
        (bool ok, bytes memory data) = _call("forward(address,uint256,uint256)", true, 33);
        assertFalse(ok, "forward succeeded");
        assertEq(data, _payload(33), "revert bytes");
    }

    /// A `nonreentrant` function releases its lock before `return`: a second call in the
    /// same transaction (transient storage persists) still enters, and the write counts.
    function testNonReentrantLockReleased() public {
        for (uint256 i = 0; i < 2; i++) {
            (bool ok, bytes memory data) =
                _call("forwardLocked(address,uint256,uint256)", false, 31);
            assertTrue(ok, "forwardLocked reverted: lock not released");
            assertEq(data, _payload(31), "returned bytes");
        }
        (bool readOk, bytes memory count) = forwarder.call(abi.encodeWithSignature("callCount()"));
        assertTrue(readOk, "callCount reverted");
        assertEq(abi.decode(count, (uint256)), 2, "two locked calls ran");
    }
}
