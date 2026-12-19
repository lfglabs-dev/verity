// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

library LegacyConditionalHelpers {
    function addU8(uint8 x, uint8 y) internal pure returns (uint8) { return x + y; }
    function checkedAdd(uint256 n) internal pure returns (uint256) { require(n > 0, "lib-selected"); return n + 1; }
    function asmMix(uint256 self, uint256 b) internal pure returns (uint256 r) { assembly { r := add(mul(self, 100), b) } }
}

contract LegacyConditionals {
    using LegacyConditionalHelpers for uint256;
    bytes32 private constant FALLBACK = 0x1111111111111111111111111111111111111111111111111111111111111111;
    uint256 private constant CONST_TRUE = true ? 11 : 22;
    uint256 private constant CONST_FALSE = false ? 11 : 22;
    mapping(uint8 => uint256) private bucket;
    uint8 private storedNarrow;
    bool private storedFlag;

    function checked(uint256 n) internal pure returns (uint256) { require(n > 0, "selected"); return n + 10; }
    function checkedAlt(uint256 n) internal pure returns (uint256) { require(n > 0, "alternate"); return n + 20; }
    function checkBool(uint256 n) internal pure returns (bool) { require(n > 1, "bool-guard"); return n > 5; }
    function failEmpty() internal pure returns (uint256) { revert(); }
    function combine(uint256 a, uint256 b) internal pure returns (uint256) { return a + b * 17; }

    /// Right-associativity, wrap-before-widen, short-circuit, ternary condition, constant init.
    function evaluate(bool flag, bool alt, uint8 a, uint16 b, uint256 n)
        external pure returns (uint256, uint16, uint16, uint256, uint256) {
        return (flag ? n : alt ? n + 1 : n + 2, flag ? a + 1 : b,
            flag ? uint8(255) + uint8(1) : uint16(5), flag ? checked(n) : 7,
            (flag ? alt : !alt) ? CONST_TRUE : CONST_FALSE);
    }
    function narrowWrap(bool flag, uint8 a, uint8 b, uint16 c) external pure returns (uint16, uint8, uint16, uint8, uint16, uint16) {
        return (flag ? a - b : c, (flag ? a - b : uint8(0)) >> 1, flag ? a * b : c,
            (flag ? ~a : uint8(0)) >> 1, flag ? LegacyConditionalHelpers.addU8(a, b) : c,
            flag ? uint8(255) + 1 : uint16(5));
    }
    function narrowShifts(bool flag, uint8 a, uint8 s, uint16 b) external pure returns (uint16, uint16, uint16, uint256) {
        return (flag ? a << s : b, flag ? a >> s : b, flag ? a ** 2 : b, uint256(flag ? uint8(-1) : uint8(1)));
    }
    function scalars(bool flag, bool a, bool b, uint8 u, uint16 v, address x, address payable y)
        external pure returns (bool, bool, uint16, address, address payable) {
        return (flag ? a : b, !(flag ? a : b), flag ? u : v, flag ? x : y, flag ? y : address(0));
    }
    function wordsAndLiterals(bool flag, bytes32 a, bytes32 b)
        external pure returns (bytes32, bytes32, uint256, uint256, uint256) {
        return (flag ? a : b, flag ? a : FALLBACK, flag ? 1 : 2, flag ? 255 : 256, flag ? 1 ether : 2 wei);
    }
    function localEffects(bool flag, uint256 x, uint256 a, uint256 b) external pure returns (uint256, uint256, uint256, uint256) {
        uint256 trace = 99; uint256 z = 7;
        uint256 r1 = flag ? (trace = a) : (trace = b);
        uint256 r2 = flag ? x++ : ++x;
        flag ? trace = a + 1 : trace = b + 1;
        r1 += (z = a + 1) >= a ? z : b;
        if (flag ? (z = a + 1) >= a : false) { r1 += z; }
        return (r1, trace, r2, flag ? (x = 1) : x);
    }
    function condEffectAndControl(bool flag, uint8 a, uint256 x)
        external pure returns (uint256, uint256, uint8, uint16) {
        uint256 r = (flag ? ++x > 5 : x++ > 10) ? combine(x, 1) : combine(x, 2);
        if (flag ? x > 3 : a > 2) { r += 10; }
        uint8 r2 = flag ? a++ : ++a;
        return (r, x, r2, flag ? (a = a + 1) : uint16(9));
    }
    function shortCircuit(bool flag, bool alt, uint256 n, uint256 m)
        external pure returns (uint256, uint256, uint256, uint256) {
        return (!flag ? 17 : LegacyConditionalHelpers.checkedAdd(n),
            (flag && checkBool(n)) ? 1 : 2, (alt || checkBool(m)) ? 3 : 4,
            flag ? (alt ? checked(n) : failEmpty()) : (alt ? checkedAlt(m) : 5));
    }
    function requireChoice(bool flag, uint256 n, uint256 m) external pure returns (uint256) {
        uint256 x = 0; require(flag ? n > 3 : n < 2, "choice"); require(flag ? (x = 1) > 0 : (x = m) > 0); return n + x;
    }
    function evaluationOrder(bool flag, bool alt, uint256 a, uint256 b) external pure returns (uint256, uint256) {
        return ((flag ? checked(a) : 1).asmMix(alt ? checkedAlt(b) : 2), combine(flag ? a : b, alt ? a.asmMix(b) : b) + ((flag ? checked(a) : 1) + (alt ? checkedAlt(b) : 2)));
    }
    function storageView(bool flag, uint8 a) external view returns (uint256, uint16, bool) {
        return (bucket[flag ? a + uint8(1) : uint8(0)], flag ? storedNarrow : uint16(500), flag ? storedFlag : !storedFlag);
    }
    function addressCastAndSeq(bool flag, uint256 x, address y) external pure returns (bool, uint256, uint256) {
        return ((flag ? address(x) : y) == address(5), combine(flag ? x : 0, x++), x);
    }
    function discardAndFlag(bool flag, uint256 a, uint256 b) external pure returns (bool, bool) {
        flag ? checked(a) : checkedAlt(b); return (flag ? (flag = false) : (flag = true), flag);
    }
}

contract LegacyConditionalState {
    uint256 private count; uint8 private small; address private last;
    mapping(address => uint256) private balances; struct Box { uint8 v; } Box private box;
    event Branch(uint8 tag, uint256 value); event Picked(address indexed who, uint256 value);
    function writeA(uint256 a) internal returns (uint256) { require(a > 0, "a"); count += a; emit Branch(1, count); return count; }
    function writeB(uint256 b) internal returns (uint256) { require(b > 0, "b"); count -= b; emit Branch(2, count); return count; }
    function callArms(bool f, uint256 a, uint256 b) external returns (uint256) { count += 1; emit Branch(0, count); return f ? writeA(a) : writeB(b); }
    function assignWrap(bool f, uint256 a, uint256 b, uint8 u, uint16 w) external returns (uint256, uint16, uint16, uint16) {
        return (f ? (count = a) : (count = b), f ? (small = u + 1) : w, f ? ++small : w, f ? box.v : w);
    }
    function selfState(bool f, address other, uint256 a) external returns (address, uint256) {
        address who = f ? address(this) : other; last = who; balances[who] += a;
        uint256 v = f ? a : balances[who]; emit Picked(who, v); return (who, balances[who]);
    }
    modifier guardCond(bool f, uint256 a, uint256 b) { require(f ? a > 0 : b > 0, "mod"); _; count += f ? 1 : 2; }
    function modOrder(bool f, uint256 a, uint256 b) external guardCond(f, a, b) returns (uint256, uint256) { return (count, f ? writeA(a) : writeB(b)); }
    function state(address k) external view returns (uint256, uint8, address, uint256) { return (count, small, last, balances[k]); }
}
