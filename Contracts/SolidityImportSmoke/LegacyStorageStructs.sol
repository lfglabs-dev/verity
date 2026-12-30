// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;
interface LegacyStructPeer { function ping() external view returns (uint256); }
struct LegacyFileRecord { uint8 code; bool active; }
library LegacyStructTypes { struct Pair { uint128 lo; uint128 hi; } }
contract LegacyStorageStructBase {
    struct ShadowRec { uint8 only; }
    uint128 private baseCanary; LegacyFileRecord internal inherited; ShadowRec private shadowed;
    function readInheritedInternal() internal view returns (uint8, bool) { return (inherited.code, inherited.active); }
    function inheritedView() external view returns (uint8) { return inherited.code; }
}
contract LegacyStorageStructs is LegacyStorageStructBase {
    struct Header { uint160 payload; int24 signedCanary; uint16 counter; uint8 marker; bool flag; }
    struct Values { uint8 tiny; bool enabled; address owner; uint32 other; bytes32 digest; uint256 wide; address payable receiver; uint16 mid; }
    struct Tight { uint248 almost; uint8 edge; address addr; uint96 exact; address addr2; uint104 spill; }
    struct WithOpaque { uint8 lead; string label; uint256[] items; mapping(uint256 => uint256) inner; uint256 tail; }
    struct Single { uint8 only; } struct Inner { uint16 p; bool q; } struct Outer { uint8 lead; Inner sub; }
    struct WithPeer { uint8 lead; LegacyStructPeer peer; } struct WithFixed { uint8 lead; uint256[2] fixedItems; }
    Header private primary; Header private secondary;
    Values public values; Single public single; Tight private tight;
    WithOpaque private opaqueRec; Outer private outer; WithPeer public withPeer; WithFixed public withFixed;
    mapping(address => Values) public byAddr; mapping(uint8 => Values) private bySmall;
    mapping(bool => LegacyStructTypes.Pair) private byFlag; mapping(address => WithOpaque) private opaqueMap;
    mapping(bytes32 => mapping(uint16 => Header)) private grid;
    mapping(bytes32 => mapping(uint16 => LegacyStructTypes.Pair)) public publicGrid;
    mapping(uint256 => mapping(uint256 => mapping(uint256 => Single))) public tri;
    mapping(LegacyStructPeer => Single) public byPeer; mapping(uint256 => Single) private byU256;
    Values[] public dynArr; Values[2] private fixArr;
    function readPacked() external view returns (uint160, uint16, uint8, bool, uint16, uint8, bool) {
        (uint8 code, bool active) = readInheritedInternal();
        return (primary.payload, primary.counter, primary.marker, primary.flag, secondary.counter, code, active);
    }
    function readValues() external view returns (uint8, bool, address, uint32, bytes32, uint256, address payable, uint16) { return (values.tiny, values.enabled, values.owner, values.other, values.digest, values.wide, values.receiver, values.mid); }
    function readTightAndOpaque() external view returns (uint248, uint8, address, uint96, address, uint104, uint8, uint256, uint8) { return (tight.almost, tight.edge, tight.addr, tight.exact, tight.addr2, tight.spill, opaqueRec.lead, opaqueRec.tail, outer.lead); }
    function readBoolOps(bool x) external view returns (bool, bool, bool, bool, bool, uint128, uint8) {
        uint8 branch = 2; if (primary.flag) { branch = 1; }
        return (primary.flag, !primary.flag, primary.flag == values.enabled, primary.flag == x, primary.flag && values.enabled, byFlag[primary.flag].lo, branch);
    }
    function readWrapping(uint8 a, uint16 b) external view returns (uint8, uint16, uint256) { return (values.tiny + a, primary.counter - b, uint256(values.tiny)); }
    function readMapped(address k, uint8 s, bool f) external view returns (bool, address, uint16, uint32, uint128, uint256) { return (byAddr[k].enabled, byAddr[k].receiver, byAddr[k].mid, bySmall[s].other, byFlag[f].hi, opaqueMap[k].tail); }
    function readGrid(bytes32 a, uint16 b) external view returns (uint16, bool, uint8) { return (grid[a][b].counter, grid[a][b].flag, byU256[uint256(values.tiny)].only); }
    function helperRead(address k) internal view returns (uint8, address) { return (primary.marker, byAddr[k].owner); }
    function readViaHelper(address k) external view returns (uint8, address) { return helperRead(k); }
    function helperPtr(Values storage r) internal view returns (uint8) { return r.tiny; }
    function rejectStorageLocal() external view returns (uint8) { Values storage r = values; return r.tiny; }
    function rejectStorageParam() external view returns (uint8) { return helperPtr(values); }
    function rejectMapStorageLocal(address k) external view returns (uint8) { mapping(address => Values) storage m = byAddr; return m[k].tiny; }
    function rejectMemoryCopy() external view returns (uint8) { Values memory m = values; return m.tiny; }
    function rejectConstructor() external pure returns (uint8) { return Outer(1, Inner(2, true)).lead; }
    function rejectNested() external view returns (uint16) { return outer.sub.p; }
    function rejectInnerMap(uint256 k) external view returns (uint256) { return opaqueRec.inner[k]; }
    function rejectInnerDynLen() external view returns (uint256) { return opaqueRec.items.length; }
    function rejectInnerFixLen() external view returns (uint256) { return withFixed.fixedItems.length; }
    function rejectDynArr() external view returns (uint8) { return dynArr[0].tiny; }
    function rejectFixArr() external view returns (uint8) { return fixArr[0].tiny; }
    function rejectThreeKey(uint256 a, uint256 b, uint256 c) external view returns (uint8) { return tri[a][b][c].only; }
    function rejectPeerMember() external view returns (LegacyStructPeer) { return withPeer.peer; }
    function rejectPeerKey(LegacyStructPeer p) external view returns (uint8) { return byPeer[p].only; }
    function rejectKeyDiv(uint256 a, uint256 b) external view returns (uint8) { return byU256[a / b].only; }
    function rejectWriteTuple(uint8 x) external { (values.tiny, single.only) = (x, x); }
    function rejectWriteParen(uint8 x) external { (values.tiny) = x; }
    function rejectWriteParenInc() external { ++(values.tiny); }
    function rejectWriteExpr(uint8 x) external returns (uint8) { uint8 r = (values.tiny = x); return r; }
    function rejectDelete() external { delete values; }
    function rejectDeleteMapped(address k) external { delete byAddr[k]; }
    function rejectDeleteGrid(bytes32 a, uint16 b) external { delete grid[a][b]; }
    function rejectCopy() external { primary = secondary; }
    function rejectCopyMapped(address k) external { byAddr[k] = values; }
    function rejectWriteStorageLocal(uint8 x) external { Values storage r = values; r.tiny = x; }
    function rejectWriteNested(uint16 x) external { outer.sub.p = x; }
    function rejectWriteInnerMap(uint256 k) external { opaqueRec.inner[k] = 1; }
    function rejectWriteDynArr(uint8 x) external { dynArr[0].tiny = x; }
    function rejectWriteSigned(int24 x) external { primary.signedCanary = x; }
    function rejectDeleteSigned() external { delete primary.signedCanary; }
    function rejectWriteDiv(uint8 x) external { values.tiny /= x; }
    function rejectWriteKeyDiv(uint256 a, uint256 b) external { byU256[a / b].only = 1; }
    function rejectWritePayable(uint8 x) external payable { values.tiny = x; }
    function rejectWriteBytes32Compound(bytes32 m) external { values.digest &= m; }
    function rejectLowLevelCall() external returns (bool) { (bool ok, ) = values.receiver.call(""); return ok; }
    function rejectLowLevelDelegate() external returns (bool) { (bool ok, ) = values.owner.delegatecall(""); return ok; }
    function rejectLowLevelTransfer() external { values.receiver.transfer(1); }
}
contract LegacyStorageStructShadowed is LegacyStorageStructBase {
    ShadowRec private shadowed;
    function rejectShadowed() external view returns (uint8) { return shadowed.only; }
    function rejectWriteShadowed(uint8 x) external { shadowed.only = x; }
}
contract LegacyStorageStructWrites is LegacyStorageStructBase {
    struct Header { uint160 payload; int24 signedCanary; uint16 counter; uint8 marker; bool flag; }
    struct Values { uint8 tiny; bool enabled; address owner; uint32 other; bytes32 digest; uint256 wide; address payable receiver; uint16 mid; }
    struct Tight { uint248 almost; uint8 edge; address addr; uint96 exact; }
    Header private primary; Header private secondary; Values public values; Tight private tight;
    mapping(address => Values) private byAddr;
    mapping(bool => LegacyStructTypes.Pair) private byFlag;
    mapping(bytes32 => mapping(uint16 => Header)) private grid;
    event Edited(address indexed owner, bool indexed flag, uint16 counter, uint8 marker);
    event Audit(uint8 beforeVal, uint8 afterVal);
    modifier locked(bool failAfter) {
        require(primary.flag, "closed"); primary.flag = false; _;
        require(!failAfter, "after"); primary.flag = true;
    }
    modifier auditInherited() {
        uint8 prev = inherited.code; _; inherited.code += 1; emit Audit(prev, inherited.code);
    }
    function bumpInternal(uint16 x) internal { primary.counter += x; }
    function setPrimary(uint160 p, uint16 c, uint8 m, bool f) public {
        primary.payload = p; primary.counter = c; primary.marker = m; primary.flag = f;
    }
    function setValues(uint8 t, bool en, address o, uint32 ot, bytes32 d, uint256 w, address payable r, uint16 mid) external {
        values.tiny = t; values.enabled = en; values.owner = o; values.other = ot;
        values.digest = d; values.wide = w; values.receiver = r; values.mid = mid;
    }
    function writeCompound(uint8 a, uint8 b, uint8 c, uint8 sh) external returns (uint8) {
        values.tiny += a; values.tiny -= b; values.tiny *= c;
        values.tiny <<= sh; values.tiny >>= sh;
        values.tiny &= 0xfe; values.tiny |= 0x01; values.tiny ^= 0x03;
        return values.tiny;
    }
    function stepIncDec(uint8 seed) external returns (uint8, uint8, uint8, uint256, bool, uint8) {
        values.tiny = seed;
        uint8 a = ++values.tiny; uint8 b = values.tiny++; uint8 c = --values.tiny; uint8 d = --values.tiny;
        uint256 w = uint256(++values.tiny); bool z = (values.tiny-- == 0);
        return (a, b, c, w, z, d);
    }
    function writeMapped(address k, bool f, bytes32 gk, uint16 gb, uint16 delta) external {
        byAddr[k].tiny += uint8(delta); byAddr[k].enabled = f;
        byAddr[values.owner].mid += delta; byAddr[address(this)].other = uint32(delta);
        byFlag[primary.flag].lo += uint128(delta);
        grid[gk][gb].counter += delta; grid[gk][gb].flag = f; ++grid[gk][gb].counter;
    }
    function deleteFields(address k, bytes32 gk, uint16 gb) external {
        delete primary.counter; delete primary.flag; delete values.receiver; delete values.digest;
        delete byAddr[k].enabled; delete grid[gk][gb].counter; delete inherited.active;
    }
    function writeTight(uint248 a, uint8 e, address ad, uint96 ex) external {
        tight.almost = a; tight.edge = e; tight.addr = ad; tight.exact = ex;
    }
    function guarded(uint16 x, bool failBody, bool failAfter, bool early)
        external locked(failAfter) auditInherited returns (uint16 result) {
        bumpInternal(x); require(!primary.flag, "unlocked");
        primary.marker += uint8(x); inherited.active = !inherited.active;
        emit Edited(values.owner, primary.flag, primary.counter, primary.marker);
        require(!failBody, "body"); result = primary.counter;
        if (early) return result;
        secondary.counter += x;
    }
    function snapshot() external view returns (uint160, uint16, uint8, bool, uint16, uint8, bool, uint128) {
        (uint8 code, bool active) = readInheritedInternal();
        return (primary.payload, primary.counter, primary.marker, primary.flag, secondary.counter, code, active, byFlag[true].lo);
    }
    function readMapped(address k, bytes32 gk, uint16 gb) external view returns (uint8, bool, uint16, uint32, uint16, bool) {
        return (byAddr[k].tiny, byAddr[k].enabled, byAddr[values.owner].mid, byAddr[address(this)].other, grid[gk][gb].counter, grid[gk][gb].flag);
    }
    function readTight() external view returns (uint248, uint8, address, uint96) {
        return (tight.almost, tight.edge, tight.addr, tight.exact);
    }
}
contract LegacyStorageStructNonpayable {
    struct Header { address owner; uint16 counter; bool flag; }
    Header private hdr; mapping(address => Header) private byAddr;
    mapping(address => uint256) private balances; uint256 private total; bool private flagCopy;
    event Applied(address indexed owner, bool indexed flagIdx, uint16 counter, bool flagPlain, uint256 balance);
    function applyStruct(address k, uint256 amt, bool fail) external returns (uint256) {
        balances[hdr.owner] += amt + uint256(hdr.counter);
        total += uint256(byAddr[address(this)].counter) + uint256(byAddr[k].counter);
        flagCopy = hdr.flag;
        emit Applied(hdr.owner, hdr.flag, hdr.counter, hdr.flag, balances[hdr.owner]);
        require(!fail, "rb");
        return balances[hdr.owner];
    }
    function bumpAndClear() external { balances[hdr.owner]++; delete balances[byAddr[address(this)].owner]; }
    function snapshot() external view returns (uint256, uint256, bool) { return (balances[hdr.owner], total, flagCopy); }
}
