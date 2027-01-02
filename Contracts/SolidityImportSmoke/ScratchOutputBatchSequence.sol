// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface IBatchTransferTarget {
    function transfer(address to, uint256 amount) external returns (bool);
}

/// Assembly calls with output in the unwritten scratch word `0x00`, in frames that a batch enters
/// by `delegatecall` to itself. Every frame makes its first such call, so only what the frame was
/// entered with tells the words apart: solc leaves the last mapping key hashed, which `probe`
/// takes from storage it then clears and `expectKey` from its calldata.
contract ScratchOutputBatchFixture {
    mapping(uint256 => uint256) private marks;
    uint256 private pending;
    uint256 private hits;

    function setPending(uint256 value) external {
        require(hits == 0);
        pending = value;
    }

    function clearHits() external {
        hits = 0;
    }

    /// At the call the storage no longer shows which key was hashed.
    function probe(address target) external {
        bytes memory data = abi.encodeCall(IBatchTransferTarget.transfer, (address(1), 1));
        uint256 key = pending;
        pending = 0;
        uint256 mark = marks[key];
        uint256 word;
        assembly ("memory-safe") {
            let success := call(gas(), target, 0, add(data, 0x20), mload(data), 0, 0x20)
            word := mload(0)
        }
        if (word == 1 && mark == 0) hits = 1;
    }

    /// Writes nothing: two calls in one batch differ only in their calldata.
    function expectKey(address target, uint256 key) external {
        bytes memory data = abi.encodeCall(IBatchTransferTarget.transfer, (address(1), 1));
        uint256 mark = marks[key];
        uint256 word;
        assembly ("memory-safe") {
            let success := call(gas(), target, 0, add(data, 0x20), mload(data), 0, 0x20)
            word := mload(0)
        }
        require(word == key + mark);
    }

    function multicall(bytes[] calldata data) external {
        for (uint256 i = 0; i < data.length; i++) {
            (bool success, ) = address(this).delegatecall(data[i]);
            require(success);
        }
    }

    function read() external view returns (uint256, uint256) {
        return (hits, pending);
    }
}
