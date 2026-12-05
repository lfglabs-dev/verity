// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

enum Tier {
    Low,
    High
}

library CheckedArgLib {
    error AmountTooLarge(uint256 value);
    error TagTooLarge(uint256 value);

    function toUint104(uint256 x) internal pure returns (uint104) {
        if (x > type(uint104).max) revert AmountTooLarge(x);
        return uint104(x);
    }

    function requireSmallTag(uint256 y) internal pure returns (uint256) {
        if (y > 100) revert TagTooLarge(y);
        return y + 1;
    }
}

interface IStatusSource {
    function getStatus() external view returns (uint256, bool);
    function getAltStatus() external view returns (uint256, bool);
    function getQuote(uint256 id) external view returns (uint16, bool, address);
    function getCheckedQuote(uint104 amount, uint256 tag) external view returns (uint16, bool, address);
    function getAltCheckedQuote(uint104 amount, uint256 tag) external view returns (uint16, bool, address);
    function getNamedQuote(uint256 id, uint256 tag, address user) external view returns (uint16, bool, address);
    function getTierStatus(Tier tier) external view returns (uint256, bool);
}

// Tuples with `int16`, `bytes2` and `enum` elements, admitted under ABI coder v2 (#2914).
interface INarrowTupleSource {
    function getSignedStatus() external view returns (int16, bool);
    function getTaggedValue() external view returns (uint256, bytes2);
    function getTierValue() external view returns (uint256, Tier);
}

interface ITarget {
    function probe(uint256 x) external view returns (uint256);
    function probeNamed(uint256 first, uint256 second, address user) external view returns (uint256);
}

interface IFactory {
    function target(uint256 id) external view returns (ITarget);
}

/// Synthetic fixture covering multi-return typed interface staticcalls and
/// general receiver expressions (internal helper, chained interface staticcall,
/// mapping/state variable, conditional) hoisted into temporaries.
contract InterfaceMultiReturnAndReceiver {
    using CheckedArgLib for uint256;

    error UnknownSource(uint256 id);
    error InvalidSelect(uint256 mode);

    struct StatusPair {
        uint256 value;
        bool ok;
    }

    uint256 internal lastValue;
    bool internal lastOk;
    uint256 internal lastProbe;
    ITarget internal defaultTarget;
    mapping(uint256 => address) internal targetById;
    mapping(uint256 => address) internal sourceById;

    function configure(address defTarget, uint256 id, address tgt, address src) external {
        defaultTarget = ITarget(defTarget);
        targetById[id] = tgt;
        sourceById[id] = src;
    }

    function readStatusDecl(address src) external returns (uint256, bool) {
        (uint256 value, bool ok) = IStatusSource(src).getStatus();
        lastValue = value;
        lastOk = ok;
        return (value, ok);
    }

    function readStatusAssign(address src) external returns (uint256, bool) {
        (lastValue, lastOk) = IStatusSource(src).getStatus();
        return (lastValue, lastOk);
    }

    function readStatusDirect(address src) external view returns (uint256, bool) {
        return IStatusSource(src).getStatus();
    }

    function readStatusElided(address src) external view returns (uint256) {
        (uint256 value, ) = IStatusSource(src).getStatus();
        return value;
    }

    function readStatusDiscarded(address src) external view returns (uint256) {
        IStatusSource(src).getStatus();
        return 7;
    }

    function readQuote(address src, uint256 id) external view returns (uint16, bool, address) {
        return IStatusSource(src).getQuote(id);
    }

    function _getTarget(uint256 id) internal view returns (ITarget) {
        return ITarget(targetById[id]);
    }

    function _getSource(uint256 id) internal view returns (IStatusSource) {
        return IStatusSource(sourceById[id]);
    }

    function probeViaHelper(uint256 id, uint256 x) external returns (uint256) {
        uint256 r = _getTarget(id).probe(x);
        lastProbe = r;
        return r;
    }

    function probeViaFactory(address factory, uint256 id, uint256 x) external returns (uint256) {
        uint256 r = IFactory(factory).target(id).probe(x);
        lastProbe = r;
        return r;
    }

    function probeViaState(uint256 x) external view returns (uint256) {
        return defaultTarget.probe(x);
    }

    function probeViaConditional(bool useDefault, uint256 id, uint256 x)
        external
        view
        returns (uint256)
    {
        return (useDefault ? defaultTarget : _getTarget(id)).probe(x);
    }

    function statusViaHelper(uint256 id) external view returns (uint256, bool) {
        return _getSource(id).getStatus();
    }

    function _checkedSource(uint256 id) internal view returns (IStatusSource) {
        address src = sourceById[id];
        if (src == address(0)) revert UnknownSource(id);
        return IStatusSource(src);
    }

    function readCheckedQuote(address src, uint256 x, uint256 y)
        external
        view
        returns (uint16, bool, address)
    {
        return IStatusSource(src).getCheckedQuote(x.toUint104(), CheckedArgLib.requireSmallTag(y));
    }

    function readCheckedQuoteViaHelper(uint256 id, uint256 x, uint256 y)
        external
        view
        returns (uint16, bool, address)
    {
        return _checkedSource(id).getCheckedQuote(x.toUint104(), CheckedArgLib.requireSmallTag(y));
    }

    function readTierStatus(address src, uint256 raw) external view returns (uint256, bool) {
        return IStatusSource(src).getTierStatus(Tier(raw));
    }

    function readTierStatusDestructured(address src, uint256 raw) external view returns (uint256) {
        (uint256 value, bool ok) = IStatusSource(src).getTierStatus(Tier(raw));
        return ok ? value + 1 : value;
    }

    function readTierStatusViaHelper(uint256 id, uint256 raw) external view returns (uint256) {
        (uint256 value, bool ok) = _checkedSource(id).getTierStatus(Tier(raw));
        return ok ? value + 1 : value;
    }

    function readNamedQuote(address src, uint256 id, uint256 tag, address user)
        external
        view
        returns (uint16, bool, address)
    {
        return IStatusSource(src).getNamedQuote({tag: tag, user: user, id: id});
    }

    function probeNamedViaHelper(uint256 id, uint256 first, uint256 second, address user)
        external
        view
        returns (uint256)
    {
        return _getTarget(id).probeNamed({second: second, user: user, first: first});
    }

    function _checkSelect(uint256 mode) internal pure returns (bool) {
        if (mode > 1) revert InvalidSelect(mode);
        return mode == 1;
    }

    function selectStatusDirect(bool alt, address src) external view returns (uint256, bool) {
        return alt ? IStatusSource(src).getAltStatus() : IStatusSource(src).getStatus();
    }

    function selectStatusAssign(bool alt, address srcA, address srcB) external returns (uint256, bool) {
        (lastValue, lastOk) = alt ? IStatusSource(srcA).getAltStatus() : IStatusSource(srcB).getStatus();
        return (lastValue, lastOk);
    }

    function selectStatusStructAssign(bool alt, address srcA, address srcB)
        external
        view
        returns (uint256, bool)
    {
        StatusPair memory res;
        (res.value, res.ok) = alt ? IStatusSource(srcA).getAltStatus() : IStatusSource(srcB).getStatus();
        return (res.value, res.ok);
    }

    function selectStatusElided(bool alt, address srcA, address srcB) external view returns (uint256) {
        (uint256 value, ) = alt ? IStatusSource(srcA).getAltStatus() : IStatusSource(srcB).getStatus();
        return value;
    }

    function selectCheckedQuoteOrder(
        uint256 mode,
        uint256 idA,
        uint256 idB,
        uint256 a,
        uint256 b,
        uint256 c,
        uint256 d
    ) external view returns (uint16, bool, address) {
        return _checkSelect(mode)
            ? _checkedSource(idA).getAltCheckedQuote(a.toUint104(), CheckedArgLib.requireSmallTag(b))
            : _checkedSource(idB).getCheckedQuote(c.toUint104(), CheckedArgLib.requireSmallTag(d));
    }

    function readSignedStatus(address src) external view returns (int16, bool) {
        return INarrowTupleSource(src).getSignedStatus();
    }

    function readSignedElided(address src) external view returns (int256) {
        (int16 value, ) = INarrowTupleSource(src).getSignedStatus();
        return value;
    }

    function readTaggedValue(address src) external view returns (uint256, bytes2) {
        return INarrowTupleSource(src).getTaggedValue();
    }

    function readTaggedDiscarded(address src) external view returns (uint256) {
        INarrowTupleSource(src).getTaggedValue();
        return 7;
    }

    function readTierValue(address src) external returns (uint256, uint256) {
        (uint256 value, Tier tier) = INarrowTupleSource(src).getTierValue();
        lastValue = value + uint256(tier);
        return (value, uint256(tier));
    }

    function readTierElided(address src) external view returns (uint256) {
        (, Tier tier) = INarrowTupleSource(src).getTierValue();
        return uint256(tier) + 1;
    }
}
