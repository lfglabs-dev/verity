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
    function rejectWrite(uint8 x) external { values.tiny = x; }
    function rejectWriteCompound(uint8 x) external { values.tiny += x; }
    function rejectWritePreInc() external { ++values.tiny; }
    function rejectWriteUnary() external { values.tiny++; }
    function rejectWriteDeleteField() external { delete values.tiny; }
    function rejectWriteMapped(address k, uint8 x) external { byAddr[k].tiny = x; }
    function rejectWriteTuple(uint8 x) external { (values.tiny, single.only) = (x, x); }
    function rejectDelete() external { delete values; }
    function rejectCopy() external { primary = secondary; }
}
contract LegacyStorageStructShadowed is LegacyStorageStructBase {
    ShadowRec private shadowed; function rejectShadowed() external view returns (uint8) { return shadowed.only; }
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
