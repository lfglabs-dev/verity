// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// `SafeERC20Lib.safeTransferFrom`'s shape: an internal helper returns a multi-result tuple
// whose second component is `bytes memory` / `string memory` taken from a conditional
// expression
//   return isEmptyOrTrueReturn(success, data) ? (true, bytes("")) : (false, data);
// with a low-level `.call` supplying `data`, an empty `bytes("")` true branch and a
// non-empty revert-bytes false branch. `attempt*` read the returned buffer (length and
// keccak); `attemptOrFail` / `attemptStringOrFail` pass it into the dynamic custom error
// `E_Failed(bool, bytes)` the library raises. The `string` forms return the same
// conditional with `string(data)` in the false branch.
contract ConditionalBytesTupleFixture {
    error E_Failed(bool success, bytes data);

    uint256 public calls;
    bool public lastOk;
    uint256 public lastLength;
    bytes32 public lastHash;

    function isEmptyOrTrueReturn(bool success, bytes memory data) internal pure returns (bool) {
        return success && data.length == 0;
    }

    function tryCall(address target, bytes memory payload)
        internal
        returns (bool, bytes memory)
    {
        (bool success, bytes memory data) = target.call(payload);
        return isEmptyOrTrueReturn(success, data) ? (true, bytes("")) : (false, data);
    }

    function tryString(address target, bytes memory payload)
        internal
        returns (bool, string memory)
    {
        (bool success, bytes memory data) = target.call(payload);
        return isEmptyOrTrueReturn(success, data) ? (true, "") : (false, string(data));
    }

    function attempt(address target, bytes memory payload) external returns (bool, uint256) {
        (bool ok, bytes memory data) = tryCall(target, payload);
        calls = calls + 1;
        lastOk = ok;
        lastLength = data.length;
        lastHash = keccak256(data);
        return (ok, data.length);
    }

    function attemptOrFail(address target, bytes memory payload)
        external
        returns (bool, uint256)
    {
        (bool ok, bytes memory data) = tryCall(target, payload);
        calls = calls + 1;
        lastOk = ok;
        lastLength = data.length;
        lastHash = keccak256(data);
        if (!ok) revert E_Failed(ok, data);
        return (ok, data.length);
    }

    function attemptString(address target, bytes memory payload)
        external
        returns (bool, uint256)
    {
        (bool ok, string memory text) = tryString(target, payload);
        calls = calls + 1;
        lastOk = ok;
        lastLength = bytes(text).length;
        lastHash = keccak256(bytes(text));
        return (ok, bytes(text).length);
    }

    function attemptStringOrFail(address target, bytes memory payload)
        external
        returns (bool, uint256)
    {
        (bool ok, string memory text) = tryString(target, payload);
        calls = calls + 1;
        lastOk = ok;
        lastLength = bytes(text).length;
        lastHash = keccak256(bytes(text));
        if (!ok) revert E_Failed(ok, bytes(text));
        return (ok, bytes(text).length);
    }

    function read() external view returns (uint256, bool, uint256, bytes32) {
        return (calls, lastOk, lastLength, lastHash);
    }
}
