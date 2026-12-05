// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

type AccountId is address;
type Amount128 is uint128;
type Fee24 is uint24;
type Delta24 is int24;
type Tag4 is bytes4;
type FlagBool is bool;

enum Mode { Idle, Active, Closed }

interface ITarget {}

// Root struct and struct-array parameters whose fields include UDVTs
// (address, uintN, intN, bytesN, bool), file- and contract-scoped enums,
// interface types, and dynamic `bytes`/`string` members (#2841).
contract SequenceFixture {
    enum Level { Low, High }

    struct StaticConfig {
        AccountId account;
        Fee24 fee;
        Delta24 delta;
        ITarget target;
        Tag4 tag;
        FlagBool active;
        Mode mode;
        Level level;
    }

    struct ProofRequest {
        AccountId account;
        Amount128 amount;
        Delta24 delta;
        Tag4 tag;
        Mode mode;
        bytes proof;
        string label;
    }

    struct Entry {
        AccountId account;
        Delta24 delta;
        Tag4 tag;
        Mode mode;
    }

    uint256 private stored;

    function readStaticCalldata(StaticConfig calldata c) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            AccountId.unwrap(c.account),
            Fee24.unwrap(c.fee),
            Delta24.unwrap(c.delta),
            address(c.target),
            Tag4.unwrap(c.tag),
            FlagBool.unwrap(c.active),
            uint8(c.mode),
            uint8(c.level)
        ));
    }

    function readStaticMemory(StaticConfig memory c) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            AccountId.unwrap(c.account),
            Fee24.unwrap(c.fee),
            Delta24.unwrap(c.delta),
            address(c.target),
            Tag4.unwrap(c.tag),
            FlagBool.unwrap(c.active),
            uint8(c.mode),
            uint8(c.level)
        ));
    }

    function readStaticCalldataFee(StaticConfig calldata c) external pure returns (uint24) {
        return Fee24.unwrap(c.fee);
    }

    function readStaticAfterHead(
        uint256 prefix,
        StaticConfig memory c,
        uint256 suffix
    ) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            prefix,
            AccountId.unwrap(c.account),
            Delta24.unwrap(c.delta),
            Tag4.unwrap(c.tag),
            uint8(c.mode),
            uint8(c.level),
            suffix
        ));
    }

    function readDynamicCalldata(ProofRequest calldata p) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            AccountId.unwrap(p.account),
            Amount128.unwrap(p.amount),
            Delta24.unwrap(p.delta),
            Tag4.unwrap(p.tag),
            uint8(p.mode),
            p.proof.length,
            keccak256(p.proof),
            bytes(p.label).length,
            keccak256(bytes(p.label))
        ));
    }

    function readDynamicMemory(ProofRequest memory p) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(
            AccountId.unwrap(p.account),
            Amount128.unwrap(p.amount),
            Delta24.unwrap(p.delta),
            Tag4.unwrap(p.tag),
            uint8(p.mode),
            p.proof.length,
            keccak256(p.proof),
            bytes(p.label).length,
            keccak256(bytes(p.label))
        ));
    }

    function readDynamicCalldataAmount(ProofRequest calldata p) external pure returns (uint128) {
        return Amount128.unwrap(p.amount);
    }

    function entryAtCalldata(Entry[] calldata xs, uint256 i) external pure returns (bytes32) {
        address acct = AccountId.unwrap(xs[i].account);
        int24 d = Delta24.unwrap(xs[i].delta);
        bytes4 t = Tag4.unwrap(xs[i].tag);
        uint8 m = uint8(xs[i].mode);
        return keccak256(abi.encodePacked(acct, d, t, m));
    }

    function entryAtMemory(Entry[] memory xs, uint256 i) external pure returns (bytes32) {
        address acct = AccountId.unwrap(xs[i].account);
        int24 d = Delta24.unwrap(xs[i].delta);
        bytes4 t = Tag4.unwrap(xs[i].tag);
        uint8 m = uint8(xs[i].mode);
        return keccak256(abi.encodePacked(acct, d, t, m));
    }

    function recordStatic(StaticConfig memory c) external returns (uint256) {
        uint256 v = uint256(Fee24.unwrap(c.fee)) + uint256(uint8(c.mode)) + uint256(uint8(c.level));
        stored = v;
        return v;
    }

    function change(uint256 x) external returns (uint256) {
        stored = x;
        return stored;
    }

    function fail() external pure {
        revert();
    }

    function read() external view returns (uint256) {
        return stored;
    }
}
