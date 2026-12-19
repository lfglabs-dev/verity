// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Assignment expressions and `++`/`--` as binary operands beside independent locals or scalar
// comparisons: reassigned locals, nested assignments, block shadowing, short-circuit `||`,
// narrow unsigned wrapping, signed `int256`/`int8` comparisons, and `using for` caller locals.
library ScalarAssignOps {
    function addChecked(uint256 a, uint256 b) internal pure returns (uint256 c) {
        require((c = a + b) >= a, "overflow");
    }
    function addWrap(uint256 a, uint256 b) internal pure returns (uint256 c) {
        unchecked { require((c = a + b) >= a, "wrap"); }
    }
    function rightWrap(uint256 x, uint256 y) internal pure returns (uint256 z) {
        x += 1;
        unchecked { require(x <= (z = x + y)); }
    }
    function subSignedWrap(int256 a, int256 b) internal pure returns (int256 r) {
        unchecked { require(((r = a - b) <= a) == (b >= 0)); }
    }
    function subInt8Wrap(int8 a, int8 b) internal pure returns (int8 r) {
        b += 0;
        unchecked { require((b >= 0) == ((r = a - b) <= a)); }
    }
}

interface IWordReader { function read(address account) external view returns (uint256); }
interface ICallbackHook { function invoke(address reader, uint256 delta, bytes calldata data) external; }

contract SequenceFixture {
    using ScalarAssignOps for uint256;
    uint256 internal saved;
    uint256 internal nonce;
    function _peek() internal view returns (uint256) { return saved; }

    function change(uint256 next) external returns (uint256) {
        uint256 mode = next % 14;
        uint256 arg = next / 14;
        uint256 r;
        if (mode == 0) {
            uint256 x = arg % 7; x += 1; uint256 z;
            uint256 y = (arg / 7 == 0) ? 5 : type(uint256).max;
            require((z = x + y) >= x); r = z + x;
        } else if (mode == 1) {
            r = ScalarAssignOps.rightWrap(arg % 11, arg / 11 == 0 ? 9 : type(uint256).max - 2);
        } else if (mode == 2) {
            uint256 x = arg % 13; uint256 copy; uint256 z; x += 2;
            require((z = (copy = x + 3)) >= x); require(copy == z); r = z;
        } else if (mode == 3) {
            uint256 x = arg % 19; uint256 y = (arg / 19) % 23; uint256 z;
            { uint256 x = y; require((z = x + 1) >= x); }
            require((z = z + x) >= x); r = z;
        } else if (mode == 4) {
            uint256 x = type(uint256).max - (arg % 3); uint256 z = 17;
            bool enabled = (arg % 2) == 1;
            require(!enabled || (z = x + 2) >= x); r = z;
        } else if (mode == 5) {
            uint8 x = uint8(arg); uint8 y = uint8(arg >> 8); uint8 z; x += 1;
            unchecked { require((z = x + y) >= x, "narrow"); } r = z;
        } else if (mode == 6) {
            uint256 k = arg % 4;
            int256 a = k == 0 ? int256(10) : k == 1 ? int256(-5) : k == 2 ? type(int256).min : type(int256).max;
            int256 b = k == 0 ? int256(3) : k == 1 ? int256(-9) : k == 2 ? int256(1) : int256(-1);
            r = uint256(ScalarAssignOps.subSignedWrap(a, b));
        } else if (mode == 7) {
            int256 a = int256(arg % 100) - 50; int256 b = int256((arg / 100) % 100) - 50; int256 d;
            require(((d = a - b) <= a) == (b >= 0));
            require((b < 0) != ((d = a - b) <= a)); r = uint256(d);
        } else if (mode == 8) {
            uint256 k = arg % 4;
            int8 a = k == 0 ? int8(10) : k == 1 ? int8(-5) : k == 2 ? type(int8).min : type(int8).max;
            int8 b = k == 0 ? int8(3) : k == 1 ? int8(-9) : k == 2 ? int8(1) : int8(-1);
            r = uint256(int256(ScalarAssignOps.subInt8Wrap(a, b)));
        } else if (mode == 9) {
            int8 a = int8(uint8(arg)); int8 b = int8(uint8(arg >> 8)); int8 d = 0; b += 0;
            require((b >= 0) == ((d = a - b) <= a)); r = uint256(int256(d));
        } else if (mode == 10) {
            uint256 c = _peek() % 1000;
            uint256 beforeVal = arg % 2 == 0 ? c : type(uint256).max - 2;
            nonce += 1;
            uint256 res = beforeVal.addChecked(5);
            require(res == c.addWrap(5)); r = res + nonce;
        } else if (mode == 11) {
            uint256 x = arg % 10; uint256 z = x; x += 0;
            require((++z) >= x); require(x <= (z--));
            uint8 nx = uint8(arg); uint8 nz = 255; nx += 0;
            unchecked { r = z + ((++nz) <= nx ? 1 : 0); }
        } else if (mode == 12) {
            uint256 x = saved; uint256 z; bool flag = (arg % 2) == 1; x += 0;
            require(((z = _peek()) >= x) == (flag == true)); r = z + x;
        } else {
            uint256 x = arg % 5; uint256 d = (arg / 5) % 4; uint256 z; x += 0;
            require((z = 100 / d) >= x); r = z;
        }
        saved = uint256(keccak256(abi.encode(saved, r)));
        return saved ^ nonce;
    }
    function fail() external { saved = 91; revert(); }
    function read() external view returns (uint256) { return saved ^ nonce; }
}

contract PostCallFixture {
    using ScalarAssignOps for uint256;
    address public immutable reader;
    address public immutable hook;
    constructor(address r, address h) { reader = r; hook = h; }
    function _query() private view returns (uint256) {
        (bool ok, bytes memory data) = reader.staticcall(
            abi.encodeWithSelector(IWordReader.read.selector, address(this)));
        require(ok && data.length >= 32);
        return abi.decode(data, (uint256));
    }
    function run(uint256 due, uint256 paid, bytes calldata data) external returns (uint256) {
        uint256 beforeVal = _query();
        ICallbackHook(hook).invoke(reader, paid, data);
        require(beforeVal.addChecked(due) <= _query(), "shortfall");
        return beforeVal;
    }
    function runTwice(uint256 due, uint256 first, uint256 second, bytes calldata data) external returns (uint256) {
        uint256 beforeVal = _query();
        ICallbackHook(hook).invoke(reader, first, data);
        require(beforeVal.addChecked(first) <= _query(), "first");
        ICallbackHook(hook).invoke(reader, second, data);
        require(beforeVal.addChecked(due) <= _query(), "shortfall");
        return beforeVal;
    }
}

contract RejectFixture {
    uint256 internal stored;
    function _failA() internal pure returns (uint256) { revert("A"); }
    function _failB() internal pure returns (uint256) { revert("B"); }
    function selfLeft(uint256 x, uint256 y) external pure returns (uint256) { require((x = x + y) >= x); return x; }
    function selfRight(uint256 x, uint256 y) external pure returns (uint256) { require(x <= (x = x + y)); return x; }
    function nestedSelf(uint256 x, uint256 y) external pure returns (uint256 z) { return (z = (x = y)) + x; }
    function branchSelf(uint256 x, uint256 y) external pure returns (uint256 z) { return (z = (y > 0 ? (x = y) : y)) + x; }
    function bothAssign(uint256 x, uint256 y) external pure returns (uint256 z) { require((z = x + y) >= (x = x + 1)); }
    function bothPanics(uint256 x, uint256 y, uint256 d) external pure returns (uint256 z) { require((z = x + y) >= (1 / d)); }
    function bothRevert() external pure returns (uint256 z) { require((z = _failA()) >= _failB()); }
    function incSelf(uint256 x) external pure returns (uint256) { require((++x) >= x); return x; }
    function assignIncSelf(uint256 x) external pure returns (uint256 z) { require((z = ++x) >= x); }
    function compoundExpr(uint256 x) external pure returns (uint256 z) { x += 0; require((z += 1) >= x); }
    function cmpReadsTarget(int256 a, int256 b) external pure returns (int256 r) { require(((r = a - b) <= a) == (r >= 0)); }
    function cmpWithStorage(int256 a, int256 b) external view returns (int256 r) { require(((r = a - b) <= a) == (int256(stored) >= 0)); }
    function storageWriteLocal(uint256 x) external returns (uint256) { uint256 y = x; return (stored = x) + y; }
    function localWriteStorage(uint256 x) external view returns (uint256 z) { return (z = x) + stored; }
    function nonAtomicUnchecked(uint256 x, uint256 y) external pure returns (uint256 z) { unchecked { require((z = x + y) >= (x + 1)); } }
}
