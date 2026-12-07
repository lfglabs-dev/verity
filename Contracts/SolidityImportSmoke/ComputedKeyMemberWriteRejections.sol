// SPDX-License-Identifier: MIT
pragma solidity ^0.8.23;

contract ComputedKeyMemberWriteRejections {
    struct Checkpoint {
        uint32 fromBlock;
        uint96 votes;
    }

    mapping(address => mapping(uint32 => Checkpoint)) public checkpoints;
    mapping(uint256 => Checkpoint) public singleMap;
    uint32 private nonce;

    function _bump32() internal returns (uint32) {
        nonce += 1;
        return nonce;
    }

    function _bump96() internal returns (uint96) {
        nonce += 1;
        return uint96(nonce);
    }

    function incKeyWrite(address d, uint32 n, uint96 v) external {
        checkpoints[d][++n].votes = v;
    }

    function assignKeyWrite(address d, uint32 n, uint96 v) external {
        checkpoints[d][n = 1].votes = v;
    }

    function statefulKeyWrite(address d, uint96 v) external {
        checkpoints[d][_bump32()].votes = v;
    }

    function computedKeyStatefulRhs(address d, uint32 n) external {
        checkpoints[d][n - 1].votes = _bump96();
    }

    function incKeyPostInc(address d, uint32 n) external returns (uint96) {
        return checkpoints[d][++n].votes++;
    }

    function singleIncKeyWrite(uint256 n, uint96 v) external {
        singleMap[++n].votes = v;
    }

    function singleStatefulKeyWrite(uint96 v) external {
        singleMap[_bump32()].votes = v;
    }

    function _pair(uint96 v) internal pure returns (uint32, uint96) {
        return (0, v);
    }

    function tupleComputedKeyWrite(address d, uint32 n, uint96 v) external {
        (n, checkpoints[d][n - 1].votes) = _pair(v);
    }
}
