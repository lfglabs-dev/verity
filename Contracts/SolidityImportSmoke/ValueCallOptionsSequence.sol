// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Call options `{value: v}` on external calls, and event arguments read from a `bytes calldata`.
//
// - A typed call `I(a).f{value: v}(args)` of a `payable` interface function without return
//   values: the value is `msg.value`, a parameter or a checked sum `a + b` (evaluated before the
//   arguments), the arguments are positional, named in declared order or named out of order
//   (solc encodes them in parameter order), and no other state follows the call.
// - A low-level `a.call{value: v}(payload)` whose result is assigned to existing locals (named
//   results, locals declared earlier, either component elided) rather than declared.
// - The event arguments `bytesN(d)` and `keccak256(d)` of a `bytes calldata` `d`, positional and
//   named.
//
// The callees are the recording value responders (`RecordingValueCallResponder`): payable
// fallbacks that record the call count, the calldata size, its first four words and the value,
// and answer with a configured length; some revert. Plus an account without code and the sender
// EOA.

interface IValueVault {
    function deposit() external payable;
    function depositFor(address who) external payable;
    function depositWith(uint256 id, uint256 tag, uint256 note) external payable;
}

interface IValueQuote {
    function quote() external payable returns (uint256);
}

contract ValueCallOptionsFixture {
    event Wrapped(address indexed vault, uint256 value, uint256 count);
    event Relayed(address indexed target, bool success, uint256 size, bytes32 hash);
    event Forwarded(address indexed target, bytes4 indexed selector, uint256 value, bytes32 dataHash);
    event Hashed(address indexed target, uint256 value, bytes32 dataHash);

    error Rejected(uint256 value);

    uint256 private counter;
    uint256 private lastSize;
    bytes32 private lastHash;

    function _who(uint256 v) internal view returns (address) {
        if (v == 7) revert Rejected(v);
        return msg.sender;
    }

    // Typed calls with a value; every state write precedes the call.
    function wrap(address vault) external payable {
        counter += 1;
        emit Wrapped(vault, msg.value, counter);
        IValueVault(vault).deposit{value: msg.value}();
    }

    function wrapFor(address vault, uint256 amount) external {
        counter += 3;
        IValueVault(vault).depositFor{value: amount}(msg.sender);
    }

    // `a + b` (Panic 0x11 on overflow) against an argument that reverts with `Rejected`: the
    // value is evaluated first.
    function wrapOrder(address vault, uint256 a, uint256 b) external {
        counter += 5;
        IValueVault(vault).depositFor{value: a + b}(_who(a));
    }

    // Named arguments behind the options: in declared order, and out of order. The parameters have
    // one type and the written order is a cycle of the declared one, so that no argument keeps its
    // position and encoding them as written would still type-check and swap every word.
    function wrapNamed(address vault, uint256 tag, uint256 note) external {
        counter += 7;
        IValueVault(vault).depositWith{value: note}({id: uint256(uint160(msg.sender)), tag: tag, note: note});
    }

    function wrapReordered(address vault, uint256 tag, uint256 note) external {
        counter += 11;
        IValueVault(vault).depositWith{value: note}({note: note, id: uint256(uint160(msg.sender)), tag: tag});
    }

    function wrapPositional(address vault, uint256 tag, uint256 note) external {
        counter += 13;
        IValueVault(vault).depositWith{value: tag}(uint256(uint160(msg.sender)), tag, note);
    }

    // Low-level value calls assigned to the named results.
    function relay(address target, bytes calldata data)
        external
        payable
        returns (bool success, bytes memory returnData)
    {
        (success, returnData) = target.call{value: msg.value}(data);
    }

    function relayFrom(address target, uint256 amount, bytes calldata data)
        external
        returns (bool success, bytes memory returnData)
    {
        (success, returnData) = target.call{value: amount}(data);
        lastSize = returnData.length;
        lastHash = keccak256(returnData);
        emit Relayed(target, success, returnData.length, keccak256(returnData));
    }

    // Two calls into the same results: the second rebinds them and sends the first's answer.
    function relayTwice(address first, address second, uint256 amount, bytes calldata data)
        external
        returns (bool success, bytes memory returnData)
    {
        (success, returnData) = first.call{value: amount}(data);
        bool firstOk = success;
        uint256 firstSize = returnData.length;
        (success, returnData) = second.call{value: 0}(returnData);
        counter += (firstOk ? 1 : 0) + firstSize * 2;
    }

    // Locals declared first, then assigned; either component elided.
    function transfer(address to, uint256 amount) external returns (bool) {
        bool ok;
        bytes memory ret;
        (ok, ret) = to.call{value: amount}("");
        counter += ret.length;
        return ok;
    }

    function transferStatus(address to, uint256 amount) external returns (bool ok) {
        (ok,) = to.call{value: amount}("");
        if (!ok) revert Rejected(amount);
    }

    function transferData(address to, uint256 amount, bytes calldata data)
        external
        returns (bytes memory ret)
    {
        (, ret) = to.call{value: amount}(data);
    }

    // Event arguments read from a `bytes calldata` parameter.
    function forward(address target, uint256 value, bytes calldata data) external {
        emit Forwarded(target, bytes4(data), value, keccak256(data));
    }

    function forwardNamed(address target, uint256 value, bytes calldata data) external {
        emit Forwarded({target: target, selector: bytes4(data), value: value, dataHash: keccak256(data)});
    }

    function hashed(address target, uint256 value, bytes calldata data) external {
        emit Hashed(target, value + 1, keccak256(data));
    }

    function read() external view returns (uint256, uint256, bytes32, uint256) {
        return (counter, lastSize, lastHash, address(this).balance);
    }
}

// The nearest unsupported shapes, each rejected with a located message.
contract ValueCallOptionsUnsupported {
    event Forwarded(address indexed target, bytes4 indexed selector, uint256 value, bytes32 dataHash);

    uint256 private counter;

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function _data(bytes calldata data) internal pure returns (bytes calldata) {
        return data;
    }

    function gasOption(address vault) external payable {
        IValueVault(vault).deposit{value: msg.value, gas: 50000}();
    }

    function statefulValue(address vault) external payable {
        IValueVault(vault).deposit{value: _bump()}();
    }

    function lowLevelGas(address target, bytes calldata data) external returns (bool ok, bytes memory ret) {
        (ok, ret) = target.call{value: 1, gas: 50000}(data);
    }

    function effectfulReorder(address vault, uint256 tag) external {
        IValueVault(vault).depositWith{value: 3}({note: _bump(), id: uint256(uint160(msg.sender)), tag: tag});
    }

    function helperSelector(address target, bytes calldata data) external {
        emit Forwarded(target, bytes4(_data(data)), 0, keccak256(data));
    }

    function memorySelector(address target, bytes calldata data) external {
        bytes memory copy = data;
        emit Forwarded(target, bytes4(copy), 0, keccak256(copy));
    }

    function valuedResult(address vault) external returns (uint256) {
        return IValueQuote(vault).quote{value: 1}();
    }
}
