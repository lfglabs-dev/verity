// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Call options `{value: v}`: a typed call `I(a).f{value: v}(args)` to a `payable` interface
// function without return values, and a low-level `a.call{value: v}(payload)` whose result
// is assigned to existing locals (named results, a declared pair, elided components) rather
// than declared. Event arguments `bytesN(d)` and `keccak256(d)` of a `bytes calldata` `d`
// (positional and named). The receivers are real contracts: one accepts and records the
// value, the caller and a hash of the calldata, and echoes its calldata as return data
// (low-level calls); one reverts with a custom error carrying the value and the calldata; one
// reverts with empty data when sent a non-zero value; one accepts and returns nothing. Plus
// an account without code and the sender EOA.

interface IValueVault {
    function deposit() external payable;
    function depositFor(address who) external payable;
}

contract ValueCallReceiver {
    uint256 private mode;
    uint256 private received;
    uint256 private calls;
    bytes32 private lastData;
    address private lastWho;

    event Got(address indexed from, uint256 value, bytes data);

    error Refused(uint256 value, bytes data);

    constructor(uint256 mode_) {
        mode = mode_;
    }

    function deposit() external payable {
        _take();
    }

    function depositFor(address who) external payable {
        _take();
        lastWho = who;
    }

    fallback(bytes calldata data) external payable returns (bytes memory) {
        _take();
        if (mode == 3) return "";
        return data;
    }

    function _take() internal {
        if (mode == 1) revert Refused(msg.value, msg.data);
        if (mode == 2 && msg.value != 0) revert();
        received += msg.value;
        calls += 1;
        lastData = keccak256(msg.data);
        emit Got(msg.sender, msg.value, msg.data);
    }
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

    function fund() external payable {}

    function _who(uint256 v) internal view returns (address) {
        if (v == 7) revert Rejected(v);
        return msg.sender;
    }

    // Typed calls with a value.
    function wrap(address vault) external payable {
        IValueVault(vault).deposit{value: msg.value}();
        counter += 1;
        emit Wrapped(vault, msg.value, counter);
    }

    function wrapFor(address vault, uint256 amount) external {
        IValueVault(vault).depositFor{value: amount}(msg.sender);
        counter += 3;
    }

    // `a + b` (Panic 0x11 on overflow) against an argument that reverts with `Rejected`.
    function wrapOrder(address vault, uint256 a, uint256 b) external payable {
        IValueVault(vault).depositFor{value: a + b}(_who(a));
        counter += 5;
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

    // Two calls into the same results: the second rebinds them.
    function relayTwice(address first, address second, bytes calldata data)
        external
        payable
        returns (bool success, bytes memory returnData)
    {
        (success, returnData) = first.call{value: msg.value}(data);
        bool firstOk = success;
        uint256 firstSize = returnData.length;
        (success, returnData) = second.call{value: 0}(returnData);
        counter += (firstOk ? 1 : 0) + firstSize * 2;
    }

    // Declared locals, then assigned; elided components.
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

    function transferData(address to, uint256 amount, bytes calldata data) external returns (bytes memory ret) {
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

    function helperSelector(address target, bytes calldata data) external {
        emit Forwarded(target, bytes4(_data(data)), 0, keccak256(data));
    }
}
