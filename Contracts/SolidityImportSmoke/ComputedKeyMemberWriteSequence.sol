// SPDX-License-Identifier: MIT
pragma solidity ^0.8.23;

library SafeCast2839 {
    function toUint128(uint256 value) internal pure returns (uint128) {
        require(value <= type(uint128).max, "SafeCast: overflow");
        return uint128(value);
    }
}

/// Exercises storage struct member writes through computed 1-key and 2-key mapping
/// indices (#2839):
/// - Compound `Comp._writeCheckpoint` shape (`checkpoints[d][n - 1].votes = newVotes`,
///   `n == 0` underflow `Panic(0x11)` leaving storage untouched vs `n > 0` overwrite vs
///   new checkpoint append);
/// - 1-key and 2-key computed arithmetic (`+`, `-`, narrow `uint32`/`uint128`, `delete`,
///   compound `+=`/`-=`, `++`, `unchecked`);
/// - Dual-revert ordering (`n == 0` `Panic(0x11)` vs RHS `100 / z` `Panic(0x12)`, and
///   outer key `Panic(0x12)` vs inner key `Panic(0x11)`);
/// - Aave v3 `ScaledBalanceTokenBase.sol:83` (`_userState[onBehalfOf].additionalData = index.toUint128()`).
contract ComputedKeyMemberWriteFixture {
    using SafeCast2839 for uint256;

    struct Checkpoint {
        uint32 fromBlock;
        uint96 votes;
    }

    struct Box {
        uint8 low;
        uint128 sibling;
        uint64 count;
    }

    struct UserState {
        uint128 balance;
        uint128 additionalData;
    }

    mapping(address => mapping(uint32 => Checkpoint)) internal checkpoints; // slot 0
    mapping(address => uint32) internal numCheckpoints; // slot 1
    mapping(uint256 => Box) private boxes; // slot 2
    mapping(address => UserState) internal userStates; // slot 3

    function writeCheckpoint(address delegatee, uint32 nCheckpoints, uint32 blockNum, uint96 newVotes)
        external
        returns (uint32)
    {
        if (nCheckpoints > 0 && checkpoints[delegatee][nCheckpoints - 1].fromBlock == blockNum) {
            checkpoints[delegatee][nCheckpoints - 1].votes = newVotes;
        } else {
            checkpoints[delegatee][nCheckpoints] = Checkpoint(blockNum, newVotes);
            numCheckpoints[delegatee] = nCheckpoints + 1;
        }
        return numCheckpoints[delegatee];
    }

    function overwriteVotes(address delegatee, uint32 nCheckpoints, uint96 newVotes) external {
        checkpoints[delegatee][nCheckpoints - 1].votes = newVotes;
    }

    function assignDualOrder(address delegatee, uint32 nCheckpoints, uint256 z) external {
        checkpoints[delegatee][nCheckpoints - 1].votes = uint96(100 / z);
    }

    function addAssignDualOrder(address delegatee, uint32 nCheckpoints, uint256 z) external {
        checkpoints[delegatee][nCheckpoints - 1].votes += uint96(100 / z);
    }

    function subAssignDualOrder(address delegatee, uint32 nCheckpoints, uint256 z) external {
        checkpoints[delegatee][nCheckpoints - 1].votes -= uint96(100 / z);
    }

    function twoKeysDualOrder(uint256 z, uint32 nCheckpoints, uint96 newVotes) external {
        checkpoints[address(uint160(100 / z))][nCheckpoints - 1].votes = newVotes;
    }

    function deleteVotes(address delegatee, uint32 nCheckpoints) external {
        delete checkpoints[delegatee][nCheckpoints - 1].votes;
    }

    function postIncVotes(address delegatee, uint32 nCheckpoints) external returns (uint96) {
        return checkpoints[delegatee][nCheckpoints - 1].votes++;
    }

    function uncheckedSubWrite(address delegatee, uint32 nCheckpoints, uint96 newVotes) external {
        unchecked {
            checkpoints[delegatee][nCheckpoints - 1].votes = newVotes;
        }
    }

    function setBoxAdd(uint256 x, uint8 v) external {
        boxes[x + 1].low = v;
    }

    function addBoxSub(uint256 x, uint128 d) external {
        boxes[x - 1].sibling += d;
    }

    function incBoxAdd(uint256 x) external returns (uint64) {
        return boxes[x + 1].count++;
    }

    function deleteBoxSub(uint256 x) external {
        delete boxes[x - 1].low;
    }

    function _mintScaled(address onBehalfOf, uint256 index) internal {
        userStates[onBehalfOf].additionalData = index.toUint128();
    }

    function mintScaled(address onBehalfOf, uint256 index) external returns (uint128) {
        _mintScaled(onBehalfOf, index);
        return userStates[onBehalfOf].additionalData;
    }

    function readCheckpoint(address delegatee, uint32 idx) external view returns (uint32, uint96) {
        return (checkpoints[delegatee][idx].fromBlock, checkpoints[delegatee][idx].votes);
    }

    function readBox(uint256 k) external view returns (uint8, uint128, uint64) {
        return (boxes[k].low, boxes[k].sibling, boxes[k].count);
    }

    function readUserState(address user) external view returns (uint128, uint128) {
        return (userStates[user].balance, userStates[user].additionalData);
    }

    function readWord(uint256 slot) external view returns (uint256 word) {
        assembly {
            word := sload(slot)
        }
    }
}
