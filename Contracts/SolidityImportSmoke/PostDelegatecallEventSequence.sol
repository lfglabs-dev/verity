// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28 <=0.8.38;

/// Post-delegatecall storage-free events and late rollback across inline-assembly
/// `delegatecall`, Solidity `target.delegatecall`, and conditional `delegatecall`/`call`.
contract PostDelegatecallEventFixture {
    uint256 public serial;
    uint256 public scratchA;
    uint256 public lastCaller;
    uint256 public lastValue;
    event Starting(address indexed sender, uint256 serial);
    event Outcome(address indexed target, bool success, uint256 size);
    event OutcomeData(address indexed target, bool success, bytes data);

    function invoke(address t, uint256 amt, bytes memory inp, bool del) internal returns (bool ok) {
        if (del) { assembly { ok := delegatecall(gas(), t, add(inp, 32), mload(inp), 0, 0) } }
        else { assembly { ok := call(gas(), t, amt, add(inp, 32), mload(inp), 0, 0) } }
    }
    function delegateOnly(address t, bytes memory inp, bool late) external payable returns (bool ok, uint256 sz) {
        serial += 1; emit Starting(msg.sender, serial);
        assembly { ok := delegatecall(gas(), t, add(inp, 32), mload(inp), 0, 0) }
        assembly { sz := returndatasize() }
        emit Outcome(t, ok, sz); require(!late, "LATE");
    }
    function highLevelDelegate(address t, bytes calldata inp, bool late) external payable returns (bool ok, uint256 sz) {
        serial += 1; emit Starting(msg.sender, serial);
        bytes memory ret; (ok, ret) = t.delegatecall(inp); sz = ret.length;
        emit OutcomeData(t, ok, ret); require(!late, "LATE");
    }
    function branchExec(address t, uint256 amt, bytes memory inp, bool del, bool late) external payable returns (bool ok, uint256 sz) {
        serial += 1; emit Starting(msg.sender, serial);
        ok = invoke(t, amt, inp, del); assembly { sz := returndatasize() }
        emit Outcome(t, ok, sz); require(!late, "LATE");
    }
    function callWriteThenDelegate(address t, bytes memory inp) external payable returns (bool ok) {
        (ok, ) = t.call(inp); serial += 1; (ok, ) = t.delegatecall(inp); }
    function emitAndRevert() external payable {
        serial += 10; emit Starting(msg.sender, serial); revert("CHILD");
    }
}

contract PostDelegatecallEventRejections {
    uint256 private serial;
    event Outcome(address indexed target, bool success, uint256 value);
    function readInPostEmit(address t, bytes memory inp) external returns (bool ok) {
        assembly { ok := delegatecall(gas(), t, add(inp, 32), mload(inp), 0, 0) }
        emit Outcome(t, ok, serial);
    }
    function secondCallAfterDelegate(address t, bytes memory inp) external returns (bool ok) {
        assembly { ok := delegatecall(gas(), t, add(inp, 32), mload(inp), 0, 0) }
        assembly { ok := call(gas(), t, 0, add(inp, 32), mload(inp), 0, 0) }
        emit Outcome(t, ok, 0);
    }
    function writeAfterPostEmit(address t, bytes memory inp) external returns (bool ok) {
        assembly { ok := delegatecall(gas(), t, add(inp, 32), mload(inp), 0, 0) }
        emit Outcome(t, ok, 0); serial = 1;
    }
}
