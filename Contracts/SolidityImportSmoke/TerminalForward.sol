// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The two inline-assembly constructs a terminal dispatcher needs before it can forward a frame:
/// the frame's own call value, and a `delegatecall` over a memory payload that keeps the outer
/// caller, value and storage address.
contract TerminalForward {
    error Late(uint256 value);
    uint256 public stored;

    /// `callvalue()` is the value the frame was entered with, not a stored or constant word.
    function valueOf() external payable returns (uint256 v) {
        assembly {
            v := callvalue()
        }
    }

    /// A `delegatecall(gas(), target, ...)` over a `bytes memory` payload: the result is the
    /// child's success bit, and the child runs in this frame's context.
    function forward(address target, uint256 word) external returns (uint256 ok) {
        bytes memory payload = abi.encode(word);
        assembly {
            ok := delegatecall(gas(), target, add(payload, 0x20), mload(payload), 0, 0)
        }
    }
}
