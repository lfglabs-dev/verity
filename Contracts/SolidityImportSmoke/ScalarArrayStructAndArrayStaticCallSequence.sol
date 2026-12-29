// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

interface IArrayView {
    function getCollaterals(address account) external view returns (address[] memory);
    function getControllers(address account) external view returns (address[] memory);
    function getSelectors(address account) external view returns (bytes4[] memory);
}

contract ScalarArrayStructAndArrayStaticCallFixture {
    error Marker(uint256 code);

    struct Box {
        uint256 tag;
        address[] items;
        uint256 total;
    }

    struct Boxes {
        address[] items;
        uint256 tag;
    }

    struct Nums {
        uint256[] nums;
        uint256 tag;
    }

    function _buildItems(uint256 n, address first) internal pure returns (address[] memory items) {
        items = new address[](n);
        if (n > 0) items[0] = first;
    }

    function _countZero(address[] memory items) internal pure returns (uint256 count) {
        for (uint256 i = 0; i < items.length; i++) {
            if (items[i] == address(0)) count += 1;
        }
    }

    function _countHit(address[] memory items, address needle) internal pure returns (uint256 count) {
        for (uint256 i = 0; i < items.length; i++) {
            if (items[i] == needle) count += 1;
        }
    }

    function _makeNums(uint256 n, uint256 x) internal pure returns (uint256[] memory out) {
        out = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = x + i;
        }
    }

    function _sumNums(uint256[] memory nums) internal pure returns (uint256 sum) {
        for (uint256 i = 0; i < nums.length; i++) {
            sum += nums[i];
        }
    }

    function _doubleNums(uint256[] memory src) internal pure returns (uint256[] memory out) {
        out = new uint256[](src.length);
        for (uint256 i = 0; i < src.length; i++) {
            out[i] = src[i] * 2;
        }
    }

    function _mutateScalars(Box memory s, uint256 delta) internal pure {
        s.tag += delta;
        s.total = s.total + s.items.length * 10;
    }

    function _rebrand(Box memory s, uint256 extra) internal pure returns (Box memory out) {
        s.tag += 1;
        out = s;
        out.total += extra;
    }

    function _touchNums(Nums memory s) internal pure returns (Nums memory out) {
        s.tag += 3;
        out = s;
        out.nums = _doubleNums(out.nums);
    }

    /// Constructor with a `T[] memory` field argument, in-place scalar field
    /// mutation, the `.items` field passed to internal helpers as `T[] memory`,
    /// whole-struct helper return and `delete` of the array member (`0x60`).
    function constructAndPass(uint256 n, uint256 tag, address needle)
        external
        pure
        returns (uint256)
    {
        address[] memory items = _buildItems(n, needle);
        Box memory s = Box(tag, items, 0);
        uint256 before = s.tag;
        s.tag += 7;
        _mutateScalars(s, 3);
        uint256 hits = _countHit(s.items, needle);
        uint256 zeros = _countZero(s.items);
        Box memory t = _rebrand(s, 5);
        delete s.items;
        delete s.total;
        return before * 100000 + s.tag * 1000 + hits * 100 + zeros * 10 + t.tag + s.items.length
            + s.total + t.items.length;
    }

    /// Named dynamic struct return: zero-initialized `out.items` is the empty
    /// array at `0x60`, `out.items` is assigned, `out` is passed through an
    /// internal `(S memory) -> (S memory)` helper and reassigned, then returned.
    function namedReturn(uint256 n, uint256 tag, address first)
        external
        pure
        returns (Box memory out)
    {
        if (out.items.length != 0) revert Marker(1);
        out.tag = tag;
        out.total = 9;
        out.items = _buildItems(n, first);
        out = _rebrand(out, n);
        return out;
    }

    /// Fallthrough named dynamic struct return (no explicit `return`).
    function fallthroughReturn(uint256 n, uint256 tag, address first)
        external
        pure
        returns (Box memory out)
    {
        if (out.items.length != 0) revert Marker(2);
        out.tag = tag;
        out.total = 11;
        out.items = _buildItems(n, first);
    }

    /// `out.items` dynamic-array-first field order, whole-struct copy and return.
    function boxesReturn(uint256 n, uint256 tag, address first)
        external
        pure
        returns (Boxes memory out)
    {
        if (out.items.length != 0) revert Marker(3);
        out.items = _buildItems(n, first);
        out.tag = tag;
        return out;
    }

    /// `uint256[]` struct field: `new uint256[]`, element writes, field passed
    /// to `uint256[] memory` helpers, field assignment from a helper result,
    /// and whole-struct helper return.
    function uintArrayStruct(uint256 n, uint256 x) external pure returns (uint256) {
        Nums memory s;
        if (s.nums.length != 0) revert Marker(4);
        s.tag = x;
        s.nums = _makeNums(n, x);
        uint256 sum = _sumNums(s.nums);
        s.nums = _doubleNums(s.nums);
        return sum + s.tag + s.nums.length + _sumNums(s.nums);
    }

    function uintNamedReturn(uint256 n, uint256 x) external pure returns (Nums memory out) {
        if (out.nums.length != 0) revert Marker(5);
        out.tag = x;
        out.nums = new uint256[](n);
        out = _touchNums(out);
        return out;
    }

    /// Direct `return I(oracle).getCollaterals(account);` from an array-returning root.
    function readDirect(address oracle, address account)
        external
        view
        returns (address[] memory)
    {
        return IArrayView(oracle).getCollaterals(account);
    }

    /// `I(oracle).getSelectors(account)` as a `bytes4[] memory` return
    /// (solc's `validator_revert_t_bytes4` checks the low 28 bytes).
    function readBytes4(address oracle, address account)
        external
        view
        returns (bytes4[] memory)
    {
        return IArrayView(oracle).getSelectors(account);
    }

    /// Local `address[] memory = I(oracle).getControllers(account);` and two
    /// interface array staticcalls in one root.
    function readSummary(address oracle, address account) external view returns (uint256) {
        address[] memory cs = IArrayView(oracle).getCollaterals(account);
        address[] memory ctrl = IArrayView(oracle).getControllers(account);
        return cs.length * 100000 + _countZero(cs) * 1000 + _countHit(cs, account) * 100
            + ctrl.length * 10 + _countZero(ctrl);
    }
}
