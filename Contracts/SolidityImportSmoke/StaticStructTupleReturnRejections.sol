// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

struct Limit { uint256 lo; uint256 hi; }
struct Fee { uint256 native; uint256 token; }
struct Receipt { uint64 nonce; Fee fee; }
struct Detail { int256 amount; string text; }
struct Pair { uint256[2] words; }

/// Neighbours of `StaticStructTupleReturnFixture` that stay rejected: an alias the per-member
/// locals cannot share, and results the return encoding does not carry.
contract StaticStructTupleReturnRejections {
    modifier onlyPositive(uint256 x) { if (x > 0) { _; } }

    function assignedAlias(uint256 x) external pure returns (Limit memory limit, uint256 y) {
        Limit memory other = Limit(x, 2);
        limit = other;
        other.lo = 1;
        y = 3;
    }

    function crossAlias(uint256 x) external pure returns (Limit memory a, Limit memory b) {
        a = b;
        b.lo = x;
    }

    function swappedAlias(uint256 x) external pure returns (Limit memory a, Limit memory b) {
        a.lo = x;
        (a, b) = (b, a);
    }

    function _twice(uint256 x) internal pure returns (Limit memory a, Limit memory b) {
        Limit memory l = Limit(x, 2);
        return (l, l);
    }

    function helperAlias(uint256 x) external pure returns (Limit memory a, Limit memory b) {
        (a, b) = _twice(x);
        a.lo = 9;
    }

    function _pair(uint256 x) internal pure returns (Limit memory a, uint256 y) {
        a.lo = x;
        y = 1;
    }

    function _rebind(Limit memory target, uint256 x) internal pure returns (uint256 y) {
        (target, y) = _pair(x);
        target.lo = 5;
    }

    function parameterRebind(uint256 x) external pure returns (Limit memory limit, uint256 y) {
        limit.lo = x;
        y = _rebind(limit, x);
    }

    function branchedModifier(uint256 x)
        external
        pure
        onlyPositive(x)
        returns (Limit memory limit, uint256 y)
    {
        limit.lo = x;
        y = 1;
    }

    function nestedBesideArray(uint256 x)
        external
        pure
        returns (Receipt memory receipt, uint256[] memory xs)
    {
        receipt.nonce = uint64(x);
        xs = new uint256[](1);
    }

    function structArray(uint256 x)
        external
        pure
        returns (Limit memory limit, Detail[] memory details, Fee memory fee)
    {
        limit.lo = x;
        details = new Detail[](0);
        fee.token = x;
    }

    function dynamicStruct(uint256 x) external pure returns (Limit memory limit, Detail memory detail) {
        limit.lo = x;
        detail.amount = 1;
    }

    function fixedMember(uint256 x) external pure returns (Limit memory limit, Pair memory pair) {
        limit.lo = x;
        pair.words[0] = x;
    }

    function fixedArray(uint256 x) external pure returns (Limit memory limit, uint256[2] memory pair) {
        limit.lo = x;
        pair[0] = x;
    }

    function rootParameterRebind(Limit memory target, uint256 x) external pure returns (uint256 y) {
        (target, y) = _pair(x);
        y += target.lo;
    }

    Limit internal stored;

    function storageTarget(uint256 x) external returns (uint256 y) {
        (stored, y) = _pair(x);
    }
}
