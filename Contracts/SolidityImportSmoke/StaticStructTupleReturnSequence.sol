// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

enum Kind { None, Quote, Send }
struct Limit { uint256 lo; uint256 hi; }
struct Fee { uint256 native; uint256 token; }
struct Receipt { bytes32 guid; uint64 nonce; Fee fee; }
struct Mixed { bool live; address who; bytes4 tag; int24 delta; Kind kind; }

/// Several results of which some are static `memory` structs (#3265). solc allocates and zeroes
/// every struct result at entry, `return` assigns the result variables, the code after `_;` runs,
/// and the ABI tuple inlines every struct, nested ones included.
contract StaticStructTupleReturnFixture {
    uint256 private value;
    uint256 private last;

    event Sent(bytes32 indexed guid, uint256 amount);

    modifier counted() {
        value += 1;
        _;
        last = value * 2;
    }

    function change(uint256 x) external returns (uint256) {
        value = x % 100000;
        last = x % 7;
        return value;
    }

    function fail() external view {
        require(value == type(uint256).max, "fail");
    }

    function read() external view returns (uint256, uint256) {
        return (value, last);
    }

    function _send(uint256 x) internal returns (Receipt memory receipt, Limit memory limit) {
        value += x % 1000;
        receipt = Receipt(bytes32(x), uint64(x >> 7), Fee(value, last));
        limit = Limit(x % 97, value);
        emit Sent(receipt.guid, limit.hi);
    }

    function _limited(uint256 x) internal pure returns (Limit memory limit, uint256 y) {
        limit = Limit(x, 2);
        y = 77;
    }

    /// Fills its parameter in place: the caller's struct changes.
    function _fill(Limit memory target, uint256 x) internal pure {
        target.lo = x;
        target.hi += 2;
    }

    // The body is one forwarded internal call, with and without result names.
    function forwards(uint256 x) external payable returns (Receipt memory receipt, Limit memory limit) {
        return _send(x);
    }

    function forwardsUnnamed(uint256 x) external returns (Receipt memory, Limit memory) {
        return _send(x);
    }

    function forwardsEither(uint256 x) external returns (Receipt memory receipt, Limit memory limit) {
        return x % 2 == 0 ? _send(x) : _send(x / 2);
    }

    function assigns(uint256 x) external pure returns (Limit memory limit, uint256 y) {
        limit = Limit(0, x);
        y = 2;
    }

    // No statement: every word is zero.
    function untouched()
        external
        pure
        returns (Limit memory limit, Receipt memory receipt, Mixed memory mixed, uint8 n)
    {}

    function untouchedUnnamed() external pure returns (Limit memory, Receipt memory) {}

    // Falls off the end with unnamed results beside named ones.
    function partlyNamed(uint256 x)
        external
        pure
        returns (Limit memory limit, uint256, Receipt memory, bool ok)
    {
        limit.lo = x;
        ok = true;
    }

    function readsBeforeWrites(uint256 x)
        external
        pure
        returns (Receipt memory receipt, uint256 seen, Limit memory limit)
    {
        seen = uint256(receipt.guid) + receipt.nonce + receipt.fee.token + limit.hi;
        limit.hi = seen + x;
        receipt.fee.native = limit.hi;
        receipt.fee.token += x % 5;
        seen = receipt.fee.native;
    }

    function besideScalars(uint256 x)
        external
        view
        returns (uint8 a, Mixed memory mixed, bool ok, Limit memory limit, int24 d)
    {
        a = uint8(x);
        mixed.live = x % 2 == 1;
        mixed.who = address(uint160(x));
        mixed.tag = bytes4(uint32(x >> 3));
        mixed.delta = int24(int256(x));
        mixed.kind = Kind(x % 3);
        ok = x > value;
        limit = Limit({hi: x, lo: last});
        d = mixed.delta;
    }

    function unnamed(uint256 x) external view returns (Limit memory, uint256, Receipt memory) {
        return (Limit(x % 5, 3), value, Receipt(bytes32(x), 5, Fee(last, 6)));
    }

    function earlyBranch(uint256 x) external view returns (Limit memory limit, Receipt memory receipt) {
        limit.lo = x;
        if (x % 3 == 0) return (limit, receipt);
        receipt.fee = Fee(x, 1);
        if (x % 3 == 1) {
            return (Limit(value, 5), receipt);
        }
        receipt.nonce = uint64(last);
        limit.hi = receipt.fee.native;
    }

    function earlyLoop(uint256 x)
        external
        pure
        returns (Limit memory limit, uint256 steps, Fee memory fee)
    {
        for (uint256 i = 0; i < 6; i++) {
            limit.lo += i;
            steps = i;
            if (i == x % 8) return (limit, i, Fee(i, x));
            fee.token += limit.lo;
        }
        limit.hi = 9;
    }

    // `return` assigns the results, then the code after `_;` writes storage.
    function modified(uint256 x) external counted returns (Limit memory limit, Fee memory fee) {
        limit.lo = value;
        if (x % 2 == 0) return (Limit(value, x), fee);
        fee = Fee(last, value);
    }

    function modifiedForward(uint256 x)
        external
        counted
        returns (Receipt memory receipt, Limit memory limit)
    {
        return _send(x);
    }

    // Tuple assignments from a helper, into results, with an elided component, and beside a member
    // of the struct that the same assignment rebinds: that member write reaches the old struct.
    function tupleAssigned(uint256 x)
        external
        returns (Limit memory limit, Receipt memory receipt, uint256 n)
    {
        limit.hi = 77;
        (receipt, limit) = _send(x);
        n = limit.hi + receipt.fee.token;
        limit.lo += 1;
    }

    function tupleElided(uint256 x) external returns (Limit memory limit, uint256 y) {
        (, limit) = _send(x);
        y = 1;
    }

    function tupleLiteral(uint256 x) external pure returns (Limit memory limit, uint256 y) {
        limit.lo = x;
        (limit, y) = (Limit(5, limit.lo), limit.lo);
    }

    function tupleRebinds(uint256 x) external pure returns (Limit memory limit, uint256 y) {
        (limit, limit.lo) = _limited(x);
        y = limit.lo;
    }

    function tupleLocals(uint256 x) external returns (Limit memory, Receipt memory) {
        (Receipt memory r, Limit memory l) = _send(x);
        r.nonce = 3;
        l.lo = 4;
        return (l, r);
    }

    // Aliases: a helper that writes through its parameter, one struct in two results, and the
    // results returned in the other order.
    function throughHelper(uint256 x) external pure returns (Limit memory limit, Limit memory other) {
        _fill(limit, x);
        _fill(other, 5);
        _fill(limit, x / 2);
    }

    function returnedTwice(uint256 x) external pure returns (Limit memory a, Limit memory b) {
        Limit memory l = Limit(x, 2);
        return (l, l);
    }

    function swapped(uint256 x) external pure returns (Limit memory a, Limit memory b) {
        a.lo = x;
        b.lo = 2;
        return (b, a);
    }

    function fromParameters(Limit memory given, uint256 x)
        external
        pure
        returns (Limit memory a, Limit memory b)
    {
        a.lo = x;
        return (given, a);
    }

    function fromStorage(uint256 x) external view returns (Limit memory a, Fee memory b) {
        a = x > 3 ? Limit(1, x) : Limit(value, 2);
        b = Fee(x, 1);
    }

    function clears(uint256 x) external pure returns (Limit memory a, Receipt memory r) {
        a = Limit(x, x);
        r.fee.token = x;
        delete a;
        delete r.fee;
        r.nonce = 1;
    }

    // The struct results move the free pointer, which decides between `Panic(0x41)` and an empty
    // revert for a length near the allocation bound.
    function decodes(bytes calldata data)
        external
        pure
        returns (Receipt memory receipt, Limit memory limit)
    {
        uint256[] memory xs = abi.decode(data, (uint256[]));
        limit.lo = xs.length;
        receipt.nonce = 3;
    }

    function decodesUnnamed(bytes calldata data) external pure returns (Limit memory, uint256) {
        uint256[] memory xs = abi.decode(data, (uint256[]));
        return (Limit(xs.length, 1), 2);
    }

    // A static struct beside a dynamic result.
    function besideArray(uint256 x)
        external
        pure
        returns (Limit memory limit, uint256[] memory xs, Mixed memory mixed)
    {
        limit.hi = x;
        xs = new uint256[](x % 4);
        if (xs.length > 1) xs[1] = 7;
        mixed.who = address(uint160(x));
        mixed.delta = -3;
    }

    function besideBytes(uint256 x)
        external
        pure
        returns (string memory s, Limit memory limit, bytes memory b)
    {
        s = "abc";
        limit.hi = x;
        b = abi.encode(x);
    }

    function besideArrayUnnamed(uint256 x) external pure returns (Limit memory, uint256[] memory) {
        uint256[] memory xs = new uint256[](2);
        xs[0] = x;
        return (Limit(x, 1), xs);
    }

    function besideArrayDecodes(bytes calldata data)
        external
        pure
        returns (Limit memory limit, uint256[] memory xs)
    {
        uint256[] memory ys = abi.decode(data, (uint256[]));
        limit.lo = ys.length;
        xs = ys;
    }
}
