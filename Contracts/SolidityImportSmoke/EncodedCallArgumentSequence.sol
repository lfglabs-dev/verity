// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A typed `view` call inside an encoded argument (#3265): an argument of another typed external
// call, a component of `abi.encode*` data, event data, a custom error's arguments and a root
// `return` tuple. solc evaluates the receiver, the value and the arguments left to right, each
// inner `STATICCALL` at its argument's position, and only then allocates and writes the encoding
// buffer, reading storage references and validating calldata as it goes; binary operands alone
// differ (legacy right to left). `check_encoded_call_argument.py` runs it A/B/C against
// `RecordingReplyResponder` accounts.

interface IEncodedView {
    function count() external view returns (uint256);
    function rate(uint256 id) external view returns (uint256);
    function level(uint256 id) external view returns (uint8);
    function owner(uint256 id) external view returns (address);
    function flag(uint256 id) external view returns (bool);
    function tag(uint256 id) external view returns (bytes4);
    function sum(uint256 a, uint256 b) external view returns (uint256);
    function pair(uint256 a, uint256 b) external view returns (uint256, uint256);
}

interface IEncodedTarget {
    function ping(uint256 id) external;
    function wrap(address to, uint256 amount) external;
    function put(uint256 a, uint256 b) external returns (uint256);
    function note(uint256 a, bytes calldata data) external;
    function pay(address to, uint256 amount) external payable;
}

// Attached with `using for`: the receiver is the first parameter.
library AttachedWords {
    error Low(uint256 a, uint256 b);

    function plus(uint256 a, uint256 b) internal pure returns (uint256) {
        unchecked {
            return a + b;
        }
    }

    function check(uint256 a, uint256 b) internal pure {
        if (a < b) {
            revert Low(a, b);
        }
    }

    function split(uint256 a, uint256 b) internal pure returns (uint256, uint256) {
        return (a ^ b, b);
    }

    function pack(uint256 a, uint256 b) internal pure returns (bytes memory) {
        return abi.encodePacked(a, b);
    }

    function sized(string memory text, uint256 b) internal pure returns (uint256) {
        return bytes(text).length ^ b;
    }

    function sizedBy(uint256 a, string memory text) internal pure returns (uint256) {
        return a ^ bytes(text).length;
    }
}

contract EncodedCallArgumentSequence {
    using AttachedWords for uint256;
    using AttachedWords for string;

    enum Kind {
        None,
        One,
        Two
    }

    error Refused(uint256 code);
    error Described(uint256 amount, string reason);
    event Noted(uint256 indexed id, uint256 amount, bytes data);

    uint256 public total;
    uint256 public seen;
    bytes32 public digest;
    mapping(uint256 => uint256) public entries;
    IEncodedView public source;
    string public label;
    // The campaign stores an invalid length word here: encoding it panics with 0x22.
    string public broken;

    constructor() {}

    function configure(address view_, uint256 key, uint256 value, string calldata text) external {
        source = IEncodedView(view_);
        entries[key] = value;
        total = value;
        label = text;
    }

    function _source() internal view returns (IEncodedView) {
        return source;
    }

    function _rate(uint256 id) internal view returns (uint256) {
        return source.rate(id);
    }

    function _guard(uint256 x) internal pure returns (uint256) {
        if (x == 0) {
            revert Refused(x);
        }
        return x;
    }

    function _ping(address t) internal returns (uint256) {
        IEncodedTarget(t).ping(total);
        total += 1;
        return total;
    }

    // Arguments of an outer typed call.
    function wrapProduct(address t, uint256 x) external {
        IEncodedTarget(t).wrap(address(this), x * _source().rate(1));
    }

    function wrapProductLeft(address t, uint256 x) external {
        IEncodedTarget(t).wrap(source.owner(1), source.rate(2) * x);
    }

    function wrapOperandOrder(address t, uint256 x) external {
        IEncodedTarget(t).wrap(address(this), _guard(x) + source.rate(1));
    }

    function putCallThenGuard(address t, uint256 x) external {
        total = IEncodedTarget(t).put(source.rate(1), _guard(x));
    }

    function putGuardThenCall(address t, uint256 x) external {
        total = IEncodedTarget(t).put(_guard(x), source.rate(1));
    }

    function putCallThenPanic(address t, uint256 x) external {
        seen = IEncodedTarget(t).put(source.rate(1), x + 1);
    }

    function putPanicThenCall(address t, uint256 x) external {
        seen = IEncodedTarget(t).put(x + 1, source.rate(1));
    }

    function putTwoCalls(address t) external {
        seen = IEncodedTarget(t).put(source.level(1), source.flag(2) ? source.rate(3) : total);
    }

    function putPingThenCount(address t) external {
        seen = IEncodedTarget(t).put(_ping(t), IEncodedView(t).count());
    }

    function putCountThenPing(address t) external {
        seen = IEncodedTarget(t).put(IEncodedView(t).count(), _ping(t));
    }

    function putStorage(address t, uint256 x) external {
        seen = IEncodedTarget(t).put(entries[x], _rate(total));
    }

    function putNested(address t, uint256 x) external {
        seen = IEncodedTarget(t).put(source.rate(source.rate(x)), total);
    }

    function payCall(address t) external payable {
        IEncodedTarget(t).pay{value: msg.value}(source.owner(1), source.rate(1));
    }

    function noteBytes(address t, bytes calldata data) external {
        IEncodedTarget(t).note(source.rate(1), data);
    }

    function noteMemory(address t, uint256 x) external {
        bytes memory data = abi.encode(x, total);
        IEncodedTarget(t).note(source.rate(1), data);
        digest = keccak256(data);
    }

    function sumStatic(address t, uint256 x) external view returns (uint256) {
        return IEncodedView(t).sum(source.rate(1), x + 1);
    }

    function pairStatic(address t, uint256 x) external view returns (uint256, uint256) {
        return IEncodedView(t).pair(x + 1, source.rate(1));
    }

    // The outer call's return data, not the inner call's, reaches `ret`.
    function lowLevel(address t, uint256 x) external {
        (bool ok, bytes memory ret) =
            t.call(abi.encodeCall(IEncodedTarget.put, (source.rate(1), x)));
        seen = ok ? ret.length : 1000 + ret.length;
        digest = keccak256(ret);
    }

    // `abi.encode*` data.
    function encodeCallData(uint256 x) external returns (bytes memory) {
        bytes memory data =
            abi.encodeCall(IEncodedTarget.wrap, (source.owner(1), x * source.rate(1)));
        digest = keccak256(data);
        return data;
    }

    function encodeCallBytes(uint256 x) external view returns (bytes memory) {
        return abi.encodeCall(
            IEncodedTarget.note, (source.rate(1), abi.encode(x + 1, source.level(1)))
        );
    }

    function encodeWords(uint256 x) external view returns (bytes memory) {
        return abi.encode(x + 1, source.rate(1), entries[x], address(source), source.flag(1));
    }

    function encodeWordsLeft(uint256 x) external view returns (bytes memory) {
        return abi.encode(source.rate(1), x + 1);
    }

    function encodeSelector(uint256 x) external view returns (bytes memory) {
        bytes memory data =
            abi.encodeWithSelector(IEncodedTarget.put.selector, source.rate(1), x + 1);
        return data;
    }

    function encodeSelectorCall(uint256 x) external view returns (bytes memory) {
        bytes memory data = abi.encodeWithSelector(source.tag(1), x + 1, source.rate(1));
        return data;
    }

    function encodeSignature(uint256 x) external view returns (bytes memory) {
        bytes memory data = abi.encodeWithSignature("put(uint256,uint256)", x + 1, source.rate(1));
        return data;
    }

    function encodePacked(uint256 x) external view returns (bytes memory) {
        return abi.encodePacked(source.level(1), x + 1, source.owner(1), source.flag(1));
    }

    function encodeNested(uint256 x) external view returns (bytes32) {
        return keccak256(abi.encode(keccak256(abi.encode(source.rate(1), x)), x + 1));
    }

    // Buffers allocated before the calls keep their words.
    function encodeMemory(uint256 x) external view returns (bytes memory, uint256) {
        uint256[] memory items = new uint256[](2);
        items[0] = x;
        items[1] = total;
        bytes memory data = abi.encode(items, source.rate(1), x);
        uint256 kept = items[0] ^ items[1];
        return (data, kept);
    }

    // solc validates or reads these siblings only after the call has run.
    function encodeCalldataArray(uint8[] calldata items) external view returns (bytes memory) {
        return abi.encode(items, source.rate(1));
    }

    function encodeLabel(uint256 x) external view returns (bytes memory) {
        return abi.encode(label, source.rate(x), broken);
    }

    // Event data, custom error arguments and a root `return` tuple.
    function emitNoted(uint256 x, bytes calldata data) external {
        emit Noted(x, source.rate(1), data);
        total += 1;
    }

    function revertDescribed(uint256 x) external view {
        if (x != 1) {
            revert Described(source.rate(1), "low");
        }
    }

    function returnTuple(uint256 x) external view returns (uint256[] memory, uint256, uint256) {
        uint256[] memory items = new uint256[](1);
        items[0] = x;
        return (items, source.rate(1), x + 1);
    }

    function returnCalls(uint256 x) external view returns (address, uint256) {
        return (source.owner(x), source.rate(x));
    }

    // `receiver.f(argument)`: legacy solc evaluates and converts the receiver after the
    // arguments, via-IR before them, so the two pipelines revert differently.
    function receiverCall(uint256 x) external view returns (uint256) {
        return source.rate(1).plus(10 / x);
    }

    function receiverArgumentCall(uint256 x) external view returns (uint256) {
        return (10 / x).plus(source.rate(1));
    }

    function receiverHashed(uint256 x) external view returns (uint256) {
        return (uint256(keccak256(abi.encode(source.rate(1)))) >> 1).plus(10 / x);
    }

    function receiverHashedArgument(uint256 x) external view returns (uint256) {
        return (10 / x).plus(uint256(keccak256(abi.encode(source.rate(1)))) >> 1);
    }

    function receiverHashedEncoded(uint256 x) external view returns (bytes memory) {
        return abi.encode((uint256(keccak256(abi.encode(source.rate(1)))) >> 1).plus(10 / x));
    }

    function receiverHashedEncodedArgument(uint256 x) external view returns (bytes memory) {
        return abi.encode((10 / x).plus(uint256(keccak256(abi.encode(source.rate(1)))) >> 1));
    }

    function receiverHashedAssigned(uint256 x) external {
        total = (uint256(keccak256(abi.encode(source.rate(1)))) >> 1).plus(10 / x);
    }

    function receiverHashedPut(address t, uint256 x) external {
        seen = IEncodedTarget(t)
            .put((uint256(keccak256(abi.encode(source.rate(1)))) >> 1).plus(10 / x), 1);
    }

    function receiverPackedPut(address t, uint256 x) external {
        seen = IEncodedTarget(t)
            .put((uint256(keccak256(abi.encodePacked(source.rate(1)))) >> 1).plus(10 / x), 1);
    }

    // Three failures with different data: legacy runs `_guard(x)`, `10 / x`, then the call.
    function receiverChained(uint256 x) external view returns (uint256) {
        return source.rate(1).plus(10 / x).plus(_guard(x));
    }

    function receiverNested(uint256 x) external view returns (uint256) {
        return (10 / x).plus(source.rate(1).plus(_guard(x)));
    }

    function receiverHelpers(uint256 x) external pure returns (uint256) {
        return _guard(x).plus(10 / x);
    }

    function receiverEnum(uint256 x) external pure returns (uint256) {
        return uint256(Kind(x)).plus(x + 1);
    }

    function receiverIndex(uint256 x) external view returns (uint256) {
        uint256[] memory items = new uint256[](2);
        items[1] = total;
        return items[x].plus(x + 1);
    }

    function receiverStorageRead(uint256 x) external view returns (uint256) {
        return entries[x].plus(x + 1);
    }

    function receiverVoid(uint256 x) external {
        source.rate(1).check(10 / x);
        total += 1;
    }

    function receiverTuple(uint256 x) external view returns (uint256) {
        (uint256 a, uint256 b) = source.rate(1).split(10 / x);
        return a ^ (b << 128);
    }

    function receiverBytes(uint256 x) external view returns (bytes memory) {
        return source.rate(1).pack(10 / x);
    }

    // The receiver's or the argument's copy to memory fails on the invalid length word.
    function receiverString(uint256 x) external view returns (uint256) {
        return broken.sized(10 / x);
    }

    function receiverStringArgument(uint256 x) external view returns (uint256) {
        return (10 / x).sizedBy(broken);
    }

    function receiverLabel(uint256 x) external view returns (uint256) {
        return label.sized(10 / x);
    }
}
