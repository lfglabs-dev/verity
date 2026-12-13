// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// A typed external `view` call returning `string memory` / `bytes memory` as an argument of
// `string.concat`, `bytes.concat` and `abi.encodePacked`: a prefix and the call (the shape
// `name = string.concat("Prefix ", IToken(token).name())` of a wrapper's `initialize`), two
// calls in one concat (the first failure wins), a helper with two named `string memory`
// results, a concat returned directly by a `view` root, and the result written to storage or
// hashed. The callees are real contracts that answer `name()`, `symbol()` and `blob()` with one
// fixed reply, or revert with it: well-formed strings (empty, short, one word, multi-word),
// trailing data, a non-minimal or unaligned head offset, dirty padding, short return data, an
// offset or length at and past `2^64 - 1`, a length past the end, and reverts with and without
// data; plus an account without code.

interface IStringSource {
    function name() external view returns (string memory);
    function symbol() external view returns (string memory);
    function blob() external view returns (bytes memory);
}

contract InterfaceStringReturnFixture {
    address private source;
    address private second;
    uint256 private counter;
    string private label;
    string private tag;
    bytes32 private digest;

    function setSources(address source_, address second_) external {
        source = source_;
        second = second_;
    }

    function relabel() external {
        counter += 1;
        label = string.concat("Prefix ", IStringSource(source).name());
    }

    function pair() external {
        label = string.concat(IStringSource(source).name(), "-", IStringSource(second).symbol());
    }

    function _names(address token) internal view returns (string memory a, string memory b) {
        a = string.concat("Wrapped ", IStringSource(token).name());
        b = string.concat("w", IStringSource(token).symbol());
    }

    function retag() external {
        (string memory a, string memory b) = _names({token: source});
        label = a;
        tag = b;
    }

    function hashBlob(uint256 salt) external returns (bytes32) {
        digest = keccak256(abi.encodePacked(salt, IStringSource(source).blob()));
        return digest;
    }

    function joinBlob() external returns (uint256) {
        bytes memory joined = bytes.concat(IStringSource(source).blob(), hex"ff");
        digest = keccak256(joined);
        return joined.length;
    }

    function prefixedView() external view returns (string memory) {
        return string.concat("Prefix ", IStringSource(source).name());
    }

    function joinedView() external view returns (bytes memory) {
        return bytes.concat(IStringSource(source).blob(), hex"ff");
    }

    function packedView(uint256 salt) external view returns (bytes memory) {
        return abi.encodePacked(salt, IStringSource(source).blob());
    }

    function readLabel() external view returns (string memory) {
        return label;
    }

    function readTag() external view returns (string memory) {
        return tag;
    }

    function readState() external view returns (uint256, bytes32) {
        return (counter, digest);
    }
}

interface IStringMutator {
    function rename() external returns (string memory);
}

// Shapes that keep a located rejection.
contract InterfaceStringReturnUnsupported {
    address private source;
    string private label;

    // Outside an encoding builtin's argument list.
    function localResult() external {
        string memory n = IStringSource(source).name();
        label = n;
    }

    // A call that may write state is not a `staticcall`: only `view` and `pure` callees are
    // admitted as concat arguments.
    function stateChanging() external {
        label = string.concat("Prefix ", IStringMutator(source).rename());
    }

    // `abi.encode` is not an encoding builtin this admits: its head and tail layout is separate.
    function encoded(uint256 salt) external view returns (bytes memory) {
        return abi.encode(salt, IStringSource(source).blob());
    }

    // A callee's `string` handed back as the root's own result.
    function forwarded() external view returns (string memory) {
        return IStringSource(source).name();
    }
}
