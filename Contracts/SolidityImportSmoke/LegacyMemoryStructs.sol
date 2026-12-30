// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;
interface LegacyMemPeer { function ping() external view returns (uint256); }
struct LegacyMemFileRec { uint8 code; bool active; }
library LegacyMemLib { struct Pair { uint8 x; uint8 y; } struct Dup { uint8 ok; } function getX(Pair memory p) internal pure returns (uint8) { return p.x; } function keepSetU8(uint8 v, Pair memory p) internal pure returns (uint8) { p.x = 13; return v; } }
contract LegacyMemBase { struct BaseRec { uint16 count; } function inheritedMem(uint16 c) external pure returns (uint16) { BaseRec memory b = BaseRec({count: c}); return b.count; } }
contract LegacyMemoryStructs is LegacyMemBase {
    using LegacyMemLib for LegacyMemLib.Pair; using LegacyMemLib for uint8;
    struct Record { uint8 tag; address owner; address payable receiver; bool enabled; bytes32 digest; }
    struct Widths { uint16 mid; uint24 tri; uint128 half; uint248 almost; uint256 wide; }
    struct Single { uint8 only; } struct Outer { Single sub; }
    struct WithPeer { uint8 tag; LegacyMemPeer peer; } struct WithString { uint8 tag; string label; }
    struct WithBytes { uint8 tag; bytes data; } struct WithDynArr { uint8 tag; uint256[] items; }
    struct WithFixArr { uint8 tag; uint256[2] items; } struct Dup { LegacyMemPeer peer; }
    uint8 private storedTag; mapping(address => uint256) private storedBalances; Single private storedSingle; mapping(uint256 => Single) private storedMap;
    function readRec(Record memory r) internal pure returns (uint8, address, address, bool, bytes32) { return (r.tag, r.owner, r.receiver, r.enabled, r.digest); }
    function relayRec(Record memory r) internal pure returns (uint8, address, address, bool, bytes32) { return readRec(r); }
    function positional(uint8 t, address o, address payable rc, bool e, bytes32 d) external pure returns (uint8, address, address, bool, bytes32) { return readRec(Record(t, o, rc, e, d)); }
    function named(uint8 t, address o, address payable rc, bool e, bytes32 d) external pure returns (uint8, address, address, bool, bytes32) { return relayRec(Record({digest: d, enabled: e, receiver: rc, owner: o, tag: t})); }
    function widths(uint16 m, uint24 tr, uint128 h, uint248 al, uint256 w) external pure returns (uint16, uint24, uint128, uint248, uint256) { Widths memory r = Widths({wide: w, almost: al, half: h, tri: tr, mid: m}); return (r.mid, r.tri, r.half, r.almost, r.wide); }
    function captured(uint8 t, address o, bool e, bytes32 d) external pure returns (uint8, address, address, bool, bytes32) { Record memory r = Record(t, o, payable(o), e, d); t = 0; o = address(0); e = false; d = 0; return relayRec(r); }
    function defaults() external pure returns (uint8, address, address, bool, bytes32, uint256) { Record memory r; Widths memory w; return (r.tag, r.owner, r.receiver, r.enabled, r.digest, w.wide); }
    function opsAndDirect(uint8 t, bool e, bytes32 d) external pure returns (uint8, bool, bytes32, uint8) { Record memory r = Record(t, address(0), address(0), e, d); uint8 br = 2; if (r.enabled) { br = 1; } uint8 sum = Record({digest: 0, enabled: false, receiver: address(0), owner: address(0), tag: t}).tag + br; return (~r.tag, !r.enabled, ~r.digest, (r.tag + 1) ^ (sum + Single(r.tag).only)); }
    function updateFields(uint8 a, uint8 b, bool f) external pure returns (uint8, uint8, uint8, uint8) { LegacyMemLib.Pair memory p; p.x = a; p.x += 1; uint8 afterAdd = p.x; p.x -= 2; uint8 oldInc = p.x++; uint8 pre = ++p.y; uint8 incs = (oldInc << 4) | pre; (p.x, p.y) = (b, a); uint8 sw = p.x; (p.x, p.x) = (11, 22); uint8 d = 255; d += 1; if (f) { p.y = d; } else { p.y = 0x81; p.y <<= 1; } return (afterAdd, incs, sw + p.x, p.y); }
    function bump(LegacyMemLib.Pair memory p) internal pure returns (uint8) { p.x += 1; return p.x; } function aliasBoth(LegacyMemLib.Pair memory p, LegacyMemLib.Pair memory q) internal pure returns (uint8) { p.x = 10; return q.x; } function take2(uint8 a, uint8 b) internal pure returns (uint8, uint8) { return (a, b); }
    function helperUpdates(uint8 a) external pure returns (uint8, uint8, uint8, uint8, uint8) { LegacyMemLib.Pair memory p = LegacyMemLib.Pair(a, 2); uint8 b1 = bump(p); require(aliasBoth(p, p) == 10); p.x += bump(p); uint8 comp = p.x; LegacyMemLib.Pair memory q = LegacyMemLib.Pair(p.x, bump(p)); (uint8 c1, ) = take2(p.x, bump(p)); return (b1, comp, q.x, q.y, c1); }
    function setKeep(LegacyMemLib.Pair memory p, uint8 v) internal pure returns (uint8) { p.x = 9; return v; } function keepSet(uint8 v, LegacyMemLib.Pair memory p) internal pure returns (uint8) { p.x = 12; return v; } function swapPair(LegacyMemLib.Pair memory p, uint8 a, uint8 b) internal pure returns (uint8, uint8) { p.x = b; p.y = a; return (p.x, p.y); }
    function helperValueSnap(uint8 a, uint8 b) external pure returns (uint8, uint8, uint8, uint8, uint8, uint8) { LegacyMemLib.Pair memory r = LegacyMemLib.Pair(a, b); uint8 r1 = setKeep(r, r.x); uint8 r2 = keepSet(r.x, r); r.x = 15; uint8 r3 = keepSet(r.getX(), r); uint8 r4 = r.x.keepSetU8(r); (uint8 sx, uint8 sy) = swapPair(r, r.x, r.y); return (r1, r2, r3, r4, sx, sy); }
    function makePair(uint8 a) internal pure returns (LegacyMemLib.Pair memory) { return LegacyMemLib.Pair(a, 3); } function makeNamedZero() internal pure returns (LegacyMemLib.Pair memory out) {} function makeTuple(uint8 a) internal pure returns (LegacyMemLib.Pair memory, uint8) { return (LegacyMemLib.Pair(a, 6), 7); }
    function makeLocal(uint8 a) internal pure returns (LegacyMemLib.Pair memory) { LegacyMemLib.Pair memory p = LegacyMemLib.Pair(a, 4); if (a == 0) { return LegacyMemLib.Pair(9, 8); } return p; } function makeNamed(uint8 a) internal pure returns (LegacyMemLib.Pair memory out) { out.x = a; out.y = 5; }
    function helperReturns(uint8 a) external pure returns (uint8, uint8, uint8, uint8, uint8) { LegacyMemLib.Pair memory p1 = makePair(a); uint8 l = makeLocal(a).y; uint8 n = makeNamed(a).y + makeNamedZero().x; (LegacyMemLib.Pair memory p5, uint8 z) = makeTuple(a); return (p1.getX(), l, n, p5.y, z + makePair(a).x); }
    function ignoreParam(Single memory) internal pure returns (uint8) { return 42; }
    function scopesAndView(address k) external view returns (uint8, bool, uint16, uint8, uint256) { LegacyMemFileRec memory fr = LegacyMemFileRec(storedTag, true); (LegacyMemLib.Pair memory lp, uint8 z) = (LegacyMemLib.Pair(5, 6), 9); uint16 sum = BaseRec(33).count + LegacyMemLib.Dup(77).ok; Record memory r = Record(storedTag, k, address(0), false, 0); return (fr.code + r.tag, fr.active, sum, ignoreParam(Single(1)) + lp.x + z, storedBalances[r.owner]); }
    function sidePos(uint8 k) external pure returns (uint8, uint8, uint8) { LegacyMemLib.Pair memory p = LegacyMemLib.Pair(k, k++); return (p.x, p.y, k); }
    function failA() internal pure returns (uint8) { revert("A"); } function failB() internal pure returns (uint8) { revert("B"); } function ordPos() external pure returns (uint8) { return LegacyMemLib.Pair(failA(), failB()).x; } function ordNam() external pure returns (uint8) { return LegacyMemLib.Pair({y: failB(), x: failA()}).x; }
    function hashMem(uint8 a, uint8 b) external pure returns (bytes32 h) { LegacyMemLib.Pair memory p = LegacyMemLib.Pair(a + 1, b); assembly { h := keccak256(p, 64) } }
    function rejectPeer() external pure returns (uint8) { WithPeer memory w; return w.tag; } function rejectShadowed() external pure returns (uint8) { Dup memory d; d; return 0; }
    function rejectString() external pure returns (uint8) { WithString memory w; return w.tag; } function rejectBytes() external pure returns (uint8) { WithBytes memory w; return w.tag; }
    function rejectDynArr() external pure returns (uint8) { WithDynArr memory w; return w.tag; } function rejectFixArr() external pure returns (uint8) { WithFixArr memory w; return w.tag; }
    function rejectNested() external pure returns (uint8) { Outer memory o; return o.sub.only; } function rejectMemDynArr() external pure returns (uint8) { Single[] memory a; return uint8(a.length); }
    function rejectMemFixArr() external pure returns (uint8) { Single[2] memory a; return a[0].only; } function rejectDelete() external pure returns (uint8) { Single memory s = Single(1); delete s; return s.only; }
    function rejectDeleteField() external pure returns (uint8) { Single memory s = Single(1); delete s.only; return s.only; } function rejectRebind() external pure returns (uint8) { Single memory s = Single(1); s = Single(2); return s.only; }
    function rejectTupRebind() external pure returns (uint8) { Single memory s = Single(1); uint8 z; (s, z) = (Single(2), 3); return s.only + z; } function rejectAlias() external pure returns (uint8) { Single memory s = Single(1); Single memory q = s; return q.only; }
    function rejectTupAlias() external pure returns (uint8) { Single memory s = Single(1); (Single memory q, ) = (s, 1); return q.only; } function idAlias(Single memory s) internal pure returns (Single memory) { return s; }
    function rejectRetAlias() external pure returns (uint8) { Single memory s = Single(1); return idAlias(s).only; } function rejectNamedSide(uint8 k) external pure returns (uint8) { return LegacyMemLib.Pair({y: k, x: k++}).x; }
    function rejectCtorDiv(uint256 a, uint256 b) external pure returns (uint8) { return Single(uint8(a / b)).only; } function rejectStorageCopy() external view returns (uint8) { Single memory s = storedSingle; return s.only; }
    function rejectStorageCopyArg() external view returns (uint8) { return ignoreParam(storedSingle); } function rejectStorageLocal() external view returns (uint8) { Single storage s = storedSingle; return s.only; }
    function takeStorage(Single storage s) internal view returns (uint8) { return s.only; } function rejectStorageParam() external view returns (uint8) { return takeStorage(storedSingle); }
    function rejectMapStorage() external view returns (uint8) { mapping(uint256 => Single) storage m = storedMap; m; return 0; } function rejectStorWholeWrite() external { Single memory s = Single(1); storedSingle = s; } function rejectStorTupleWrite() external { Single memory s = Single(1); (storedSingle.only, storedMap[0].only) = (s.only, 2); }
    modifier badModParam(Single memory s) { require(s.only > 0); _; } function rejectModParam() external pure badModParam(Single(1)) returns (uint8) { return 1; }
    function rejectAsmMload(uint8 a) external pure returns (uint256 v) { Single memory s = Single(a); assembly { v := mload(s) } }
}
contract LegacyMemoryStructsState {
    struct Entry { address owner; uint8 count; }
    uint256 private total; uint8 private small; mapping(address => uint256) private balances; Entry private stored; mapping(uint256 => mapping(uint256 => uint256)) private mm;
    event Recorded(address indexed owner, uint8 count, uint256 total);
    modifier withMemGuard(uint8 x) { Entry memory g = Entry(stored.owner, x); g.count += 1; small += g.count; _; }
    function idU(uint256 a) internal pure returns (uint256) { return a; } function mapKeyId(uint8 x) external returns (uint256) { uint256 k = uint256(x) + 1; mm[idU(k)][5]++; return mm[k][5]; }
    function step(Entry memory e) internal returns (uint8) { e.count += 1; total += e.count; emit Recorded(e.owner, e.count, total); return e.count; }
    function creditFromStored(uint8 x) public returns (uint8) { Entry memory m = Entry(stored.owner, stored.count + x); balances[m.owner] += m.count; return m.count; }
    function record(uint8 x, bool ok) external withMemGuard(x) returns (address, uint8, uint256) { Entry memory e = Entry(address(this), x); e.count += 1; uint8 b = step(e); small += creditFromStored(b); emit Recorded(e.owner, e.count, total); require(ok, "rb"); return (e.owner, e.count, total); }
    function writeStoredFromMem(uint8 x) external returns (uint8) { Entry memory m = Entry(stored.owner, x); stored.count = m.count; return stored.count; }
    function state() external view returns (uint256, uint8, uint256) { return (total, small, balances[address(this)]); }
}
