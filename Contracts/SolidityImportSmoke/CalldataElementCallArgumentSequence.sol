// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Array elements and struct members read from calldata (or memory) as whole arguments of a typed
// interface call (#3265). solc evaluates the callee's address, then each argument left to right:
// an index out of range panics with 0x32 and a calldata word that does not fit its type reverts
// with empty data at the argument's own position, before the arguments on its right, the encoding,
// any code check and the call. `check_calldata_element_call_argument.py` runs it A/B/C.

interface IElementView {
    function allowed(bytes32 handle, address account) external view returns (bool);
    function rate(uint256 a, uint256 b) external view returns (uint256);
    function narrow(uint64 amount, bool flag, address account) external view returns (uint256);
    function owner(address account) external view returns (address);
}

interface IElementTarget {
    function put(bytes32 handle, uint256 amount) external returns (uint256);
    function note(uint64 amount, bool flag) external;
}

struct Entry {
    bytes32 handle;
    address account;
    uint64 amount;
    bool flag;
}

contract CalldataElementCallArgumentSequence {
    uint256 private total;
    uint256 private seen;

    error Refused(uint256 index);

    // Elements of each supported width, alone and beside another argument that reverts.
    function word(IElementView t, bytes32[] calldata handles, uint256 i) external view returns (bool) {
        return t.allowed(handles[i], msg.sender);
    }

    function account(IElementView t, address[] calldata accounts, uint256 i) external view returns (address) {
        return t.owner(accounts[i]);
    }

    function narrowPair(IElementView t, uint64[] calldata amounts, bool[] calldata flags, uint256 i, uint256 j)
        external
        returns (uint256)
    {
        seen = t.narrow(amounts[i], flags[j], msg.sender);
        return seen;
    }

    function widened(IElementView t, uint64[] calldata amounts, bytes32[] calldata handles, uint256 i, uint256 j)
        external
        view
        returns (uint256)
    {
        return t.rate(amounts[i], uint256(handles[j]));
    }

    function indexThenDivision(IElementView t, uint256[] calldata xs, uint256 i, uint256 d)
        external
        view
        returns (uint256)
    {
        return t.rate(xs[i], 10 / d);
    }

    function divisionThenIndex(IElementView t, uint256[] calldata xs, uint256 i, uint256 d)
        external
        view
        returns (uint256)
    {
        return t.rate(10 / d, xs[i]);
    }

    function indexThenGuard(IElementView t, uint256[] calldata xs, uint256 i) external view returns (uint256) {
        return t.rate(xs[i], _guard(i));
    }

    function guardThenIndex(IElementView t, uint256[] calldata xs, uint256 i) external view returns (uint256) {
        return t.rate(_guard(i), xs[i]);
    }

    // Members of static structs.
    function member(IElementView t, Entry[] calldata entries, uint256 i) external view returns (bool) {
        return t.allowed(entries[i].handle, entries[i].account);
    }

    function memberNarrow(IElementView t, Entry[] calldata entries, uint256 i, uint256 j)
        external
        view
        returns (uint256)
    {
        return t.narrow(entries[i].amount, entries[j].flag, entries[i].account);
    }

    function rootMember(IElementView t, Entry calldata entry, uint256 d) external view returns (uint256) {
        return t.rate(entry.amount, 10 / d);
    }

    // The callee's address is evaluated and validated before the arguments.
    function target(address[] calldata targets, uint256[] calldata xs, uint256 i, uint256 j)
        external
        view
        returns (uint256)
    {
        return IElementView(targets[i]).rate(xs[j], 1);
    }

    // An inner view call runs, and can revert, before a later element is read.
    function callThenIndex(IElementView t, uint256[] calldata xs, uint256 i, uint256 j)
        external
        view
        returns (uint256)
    {
        return t.rate(t.rate(xs[i], 1), xs[j]);
    }

    function storageThenIndex(IElementView t, uint256[] calldata xs, uint256 i) external returns (uint256) {
        seen = xs.length;
        return t.rate(seen, xs[i]);
    }

    // Positions of the call.
    function statement(IElementView t, bytes32[] calldata handles, uint256 i) external {
        seen = i;
        t.allowed(handles[i], msg.sender);
        total += 1;
    }

    function refuse(IElementView t, bytes32[] calldata handles) external {
        for (uint256 i = 0; i < handles.length; i++) {
            if (!t.allowed(handles[i], msg.sender)) revert Refused(i);
        }
        total += handles.length;
    }

    function everyMember(IElementView t, Entry[] calldata entries) external view returns (bool) {
        for (uint256 i = 0; i < entries.length; i++) {
            if (!t.allowed(entries[i].handle, entries[i].account)) return false;
        }
        return true;
    }

    function skipping(IElementView t, uint256[] calldata xs, uint256 skipped) external returns (uint256) {
        for (uint256 i = 0; i < xs.length; i++) {
            if (xs[i] == skipped) continue;
            total ^= t.rate(xs[i], i);
        }
        return total;
    }

    function shortCircuit(IElementView t, bytes32[] calldata handles, uint256 i) external view returns (bool) {
        return i < handles.length && t.allowed(handles[i], msg.sender);
    }

    function helper(IElementView t, bytes32[] calldata handles, uint256 i) external view returns (uint256) {
        _requireAllowed(t, handles);
        return _allowedAt(t, handles, i) ? 1 : 2;
    }

    function _requireAllowed(IElementView t, bytes32[] calldata handles) internal view {
        for (uint256 i = 0; i < handles.length; i++) {
            if (!t.allowed(handles[i], msg.sender)) revert Refused(i);
        }
    }

    function _allowedAt(IElementView t, bytes32[] calldata handles, uint256 i) internal view returns (bool) {
        return t.allowed(handles[i], msg.sender);
    }

    // Index arithmetic, and an argument on either side that changes the index.
    function checkedIndex(IElementView t, uint256[] calldata xs, uint256 i) external view returns (uint256) {
        return t.rate(xs[i + 1], i);
    }

    function uncheckedIndex(IElementView t, uint256[] calldata xs, uint256 i) external view returns (uint256) {
        unchecked {
            return t.rate(xs[i + 1], xs[i - 1]);
        }
    }

    function elementThenIncrement(IElementView t, uint256[] calldata xs, uint256 i) external view returns (uint256) {
        return t.rate(xs[i], i++);
    }

    function incrementThenElement(IElementView t, uint256[] calldata xs, uint256 i) external returns (uint256) {
        total = t.rate(i++, xs[i]);
        return i;
    }

    // Memory elements take the same path; an argument on the right may write the array.
    function memoryElement(IElementView t, uint256 n, uint256 i, uint256 d) external view returns (uint256) {
        uint256[] memory items = new uint256[](n);
        for (uint256 k = 0; k < items.length; k++) {
            items[k] = k + 5;
        }
        return t.rate(items[i], 10 / d);
    }

    function memoryWritten(IElementView t, uint256 x) external view returns (uint256) {
        uint256[] memory items = new uint256[](2);
        items[0] = x;
        return t.rate(items[0], _overwrite(items));
    }

    function _overwrite(uint256[] memory items) internal pure returns (uint256) {
        items[0] = 77;
        return items[1];
    }

    function _guard(uint256 i) internal pure returns (uint256) {
        if (i >= 2) revert Refused(i);
        return i;
    }

    // Calls that are not `view`: with a result (`CALL`, no code check) and without (code check).
    function put(IElementTarget t, bytes32[] calldata handles, uint64[] calldata amounts, uint256 i, uint256 j)
        external
        returns (uint256)
    {
        return t.put(handles[i], amounts[j]);
    }

    function note(IElementTarget t, uint64[] calldata amounts, bool[] calldata flags, uint256 i, uint256 j)
        external
    {
        seen = i;
        t.note(amounts[i], flags[j]);
        total += 1;
    }

    function noteMember(IElementTarget t, Entry[] calldata entries, uint256 i, uint256 j) external {
        t.note(entries[i].amount, entries[j].flag);
    }

    function putIncrement(IElementTarget t, bytes32[] calldata handles, uint256 i) external returns (uint256) {
        t.put(handles[i], i++);
        return i;
    }
}
