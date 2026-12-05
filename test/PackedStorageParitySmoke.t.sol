// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// Solidity layout of `StorageStructPackedParitySmoke.st`:
/// word 0 = `lo` (bits 0..127) | `hi` (bits 128..255);
/// word 1 = `bit` (bit 0) | `mid` (bits 8..15) | `top` (bits 248..255), kept as a raw
///          word because Solidity has no 1-bit or byte-at-offset-31 members;
/// word 2 = `owner` (bits 0..159) | `flag` (bits 160..167) | `ready` (bits 168..175).
contract StorageStructPackedReference {
    struct Inner1 {
        address owner;
        bool flag;
        bool ready;
    }

    struct S {
        uint128 lo;
        uint128 hi;
        uint256 innerWord0;
        Inner1 inner1;
    }

    S internal st;

    function _setSlice(uint256 word, uint256 offset, uint256 width, uint256 value)
        internal
        pure
        returns (uint256)
    {
        uint256 mask = ((uint256(1) << width) - 1) << offset;
        return (word & ~mask) | ((value << offset) & mask);
    }

    function setLo(uint256 value) external {
        // Truncation is the Solidity behaviour the Verity masking is compared with.
        // forge-lint: disable-next-line(unsafe-typecast)
        st.lo = uint128(value);
    }

    function getLo() external view returns (uint256) {
        return st.lo;
    }

    function setHi(uint256 value) external {
        // Truncation is the Solidity behaviour the Verity masking is compared with.
        // forge-lint: disable-next-line(unsafe-typecast)
        st.hi = uint128(value);
    }

    function getHi() external view returns (uint256) {
        return st.hi;
    }

    function setBit(uint256 value) external {
        st.innerWord0 = _setSlice(st.innerWord0, 0, 1, value);
    }

    function getBit() external view returns (uint256) {
        return st.innerWord0 & 1;
    }

    function setMid(uint256 value) external {
        st.innerWord0 = _setSlice(st.innerWord0, 8, 8, value);
    }

    function getMid() external view returns (uint8) {
        // Truncation is the Solidity behaviour the Verity masking is compared with.
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint8(st.innerWord0 >> 8);
    }

    function setTop(uint256 value) external {
        st.innerWord0 = _setSlice(st.innerWord0, 248, 8, value);
    }

    function getTop() external view returns (uint256) {
        return st.innerWord0 >> 248;
    }

    function setOwner(address value) external {
        st.inner1.owner = value;
    }

    function getOwner() external view returns (address) {
        return st.inner1.owner;
    }

    function setFlag(bool value) external {
        st.inner1.flag = value;
    }

    function getFlag() external view returns (bool) {
        return st.inner1.flag;
    }

    function setReady(bool value) external {
        st.inner1.ready = value;
    }

    function getReady() external view returns (bool) {
        return st.inner1.ready;
    }

    function writeBothReadLo(uint256 x, uint256 y) external returns (uint256) {
        // Truncation is the Solidity behaviour the Verity masking is compared with.
        // forge-lint: disable-next-line(unsafe-typecast)
        st.lo = uint128(x);
        // Truncation is the Solidity behaviour the Verity masking is compared with.
        // forge-lint: disable-next-line(unsafe-typecast)
        st.hi = uint128(y);
        return st.lo;
    }
}

/// Same declaration order as `ScalarBytePackingSmoke` (`solc --storage-layout`:
/// a, b, c, d at bytes 0..3, e at bytes 4..5, owner at bytes 6..25, tail at slot 1).
contract ScalarBytePackingReference {
    bool internal a;
    bool internal b;
    uint8 internal c;
    uint8 internal d;
    uint16 internal e;
    address internal owner;
    uint256 internal tail;

    function setA(bool value) external {
        a = value;
    }

    function getA() external view returns (bool) {
        return a;
    }

    function setB(bool value) external {
        b = value;
    }

    function getB() external view returns (bool) {
        return b;
    }

    function setC(uint256 value) external {
        // Truncation is the Solidity behaviour the Verity masking is compared with.
        // forge-lint: disable-next-line(unsafe-typecast)
        c = uint8(value);
    }

    function getC() external view returns (uint8) {
        return c;
    }

    function setD(uint8 value) external {
        d = value;
    }

    function getD() external view returns (uint8) {
        return d;
    }

    function setE(uint16 value) external {
        e = value;
    }

    function getE() external view returns (uint16) {
        return e;
    }

    function setOwner(address value) external {
        owner = value;
    }

    function getOwner() external view returns (address) {
        return owner;
    }

    function setTail(uint256 value) external {
        tail = value;
    }

    function getTail() external view returns (uint256) {
        return tail;
    }
}

/// Same declaration order as `ScalarByteSpillSmoke`: `second` spills to slot 1.
contract ScalarByteSpillReference {
    uint128 internal x;
    uint120 internal y;
    bool internal first;
    bool internal second;

    function setFirst(bool value) external {
        first = value;
    }

    function setSecond(bool value) external {
        second = value;
    }

    function getSecond() external view returns (bool) {
        return second;
    }
}

/// Compiled packed storage (StorageStruct `packed(offset, width)` members and
/// auto-packed Bool/Uint8 scalars) matches Solidity: the same slot words after
/// every write and the same return data for every read (#3103, #3104).
contract PackedStorageParitySmokeTest is Test, YulTestBase {
    address internal structSmoke;
    address internal structRef;
    address internal scalarSmoke;
    address internal scalarRef;
    address internal spillSmoke;
    address internal spillRef;

    function setUp() public {
        structSmoke = deployCompiledVerityModule(
            "Contracts.Smoke.StorageStructPackedParitySmoke", "StorageStructPackedParitySmoke", _smokeYulDir()
        );
        structRef = address(new StorageStructPackedReference());
        scalarSmoke = deployCompiledVerityModule(
            "Contracts.Smoke.ScalarBytePackingSmoke", "ScalarBytePackingSmoke", _smokeYulDir()
        );
        scalarRef = address(new ScalarBytePackingReference());
        spillSmoke = deployCompiledVerityModule(
            "Contracts.Smoke.ScalarByteSpillSmoke", "ScalarByteSpillSmoke", _smokeYulDir()
        );
        spillRef = address(new ScalarByteSpillReference());
    }

    function _same(address smoke, address ref, bytes memory callData, uint256 slots) internal {
        (bool okV, bytes memory outV) = smoke.call(callData);
        (bool okS, bytes memory outS) = ref.call(callData);
        assertTrue(okV, "verity call reverted");
        assertTrue(okS, "reference call reverted");
        assertEq(outV, outS, "return data differs");
        for (uint256 i = 0; i < slots; i++) {
            assertEq(vm.load(smoke, bytes32(i)), vm.load(ref, bytes32(i)), "slot word differs");
        }
    }

    function _structSame(bytes memory callData) internal {
        _same(structSmoke, structRef, callData, 3);
    }

    function _structReads() internal {
        _structSame(abi.encodeWithSignature("getLo()"));
        _structSame(abi.encodeWithSignature("getHi()"));
        _structSame(abi.encodeWithSignature("getBit()"));
        _structSame(abi.encodeWithSignature("getMid()"));
        _structSame(abi.encodeWithSignature("getTop()"));
        _structSame(abi.encodeWithSignature("getOwner()"));
        _structSame(abi.encodeWithSignature("getFlag()"));
        _structSame(abi.encodeWithSignature("getReady()"));
    }

    function _scalarSame(bytes memory callData) internal {
        _same(scalarSmoke, scalarRef, callData, 2);
    }

    function _scalarReads() internal {
        _scalarSame(abi.encodeWithSignature("getA()"));
        _scalarSame(abi.encodeWithSignature("getB()"));
        _scalarSame(abi.encodeWithSignature("getC()"));
        _scalarSame(abi.encodeWithSignature("getD()"));
        _scalarSame(abi.encodeWithSignature("getE()"));
        _scalarSame(abi.encodeWithSignature("getOwner()"));
        _scalarSame(abi.encodeWithSignature("getTail()"));
    }

    /// The #3103 reproduction returns 7, not 9.
    function testWriteBothReadLo() public {
        (bool ok, bytes memory out) =
            structSmoke.call(abi.encodeWithSignature("writeBothReadLo(uint256,uint256)", 7, 9));
        assertTrue(ok);
        assertEq(abi.decode(out, (uint256)), 7);
        assertEq(uint256(vm.load(structSmoke, bytes32(0))), 7 + (9 << 128));
    }

    function testFuzzStructWriteBothReadLo(uint256 x, uint256 y) public {
        _structSame(abi.encodeWithSignature("writeBothReadLo(uint256,uint256)", x, y));
    }

    /// Every member write keeps its neighbours and masks dirty high bits.
    function testFuzzStructMembers(
        uint256 lo,
        uint256 hi,
        uint256 bit,
        uint256 mid,
        uint256 top,
        address owner,
        bool flag,
        bool ready
    ) public {
        _structSame(abi.encodeWithSignature("setHi(uint256)", hi));
        _structSame(abi.encodeWithSignature("setLo(uint256)", lo));
        _structSame(abi.encodeWithSignature("setTop(uint256)", top));
        _structSame(abi.encodeWithSignature("setBit(uint256)", bit));
        _structSame(abi.encodeWithSignature("setMid(uint256)", mid));
        _structSame(abi.encodeWithSignature("setReady(bool)", ready));
        _structSame(abi.encodeWithSignature("setOwner(address)", owner));
        _structSame(abi.encodeWithSignature("setFlag(bool)", flag));
        _structReads();
        _structSame(abi.encodeWithSignature("setLo(uint256)", hi));
        _structSame(abi.encodeWithSignature("setFlag(bool)", !flag));
        _structReads();
    }

    function testStructBoundaryValues() public {
        _structSame(abi.encodeWithSignature("setLo(uint256)", type(uint256).max));
        _structSame(abi.encodeWithSignature("setHi(uint256)", uint256(1) << 128));
        _structSame(abi.encodeWithSignature("setBit(uint256)", uint256(2)));
        _structSame(abi.encodeWithSignature("setMid(uint256)", uint256(0x1ff)));
        _structSame(abi.encodeWithSignature("setTop(uint256)", type(uint256).max));
        _structSame(abi.encodeWithSignature("setOwner(address)", address(type(uint160).max)));
        _structReads();
    }

    function testFuzzScalarBytes(
        bool a,
        bool b,
        uint256 c,
        uint8 d,
        uint16 e,
        address owner,
        uint256 tail
    ) public {
        _scalarSame(abi.encodeWithSignature("setTail(uint256)", tail));
        _scalarSame(abi.encodeWithSignature("setOwner(address)", owner));
        _scalarSame(abi.encodeWithSignature("setA(bool)", a));
        _scalarSame(abi.encodeWithSignature("setB(bool)", b));
        _scalarSame(abi.encodeWithSignature("setC(uint256)", c));
        _scalarSame(abi.encodeWithSignature("setD(uint8)", d));
        _scalarSame(abi.encodeWithSignature("setE(uint16)", e));
        _scalarReads();
        _scalarSame(abi.encodeWithSignature("setA(bool)", !a));
        _scalarSame(abi.encodeWithSignature("setC(uint256)", uint256(d)));
        _scalarReads();
    }

    function testScalarBytesSharedWord() public {
        _scalarSame(abi.encodeWithSignature("setA(bool)", true));
        _scalarSame(abi.encodeWithSignature("setB(bool)", true));
        _scalarSame(abi.encodeWithSignature("setC(uint256)", uint256(0x1ab)));
        _scalarSame(abi.encodeWithSignature("setOwner(address)", address(0xabcd)));
        assertEq(uint256(vm.load(scalarSmoke, bytes32(0))), 1 + (1 << 8) + (0xab << 16) + (0xabcd << 48));
        _scalarSame(abi.encodeWithSignature("setA(bool)", false));
        _scalarReads();
    }

    /// A Bool byte holding a non-0/1 value (written outside the contract) reads as
    /// `true` in both, and its neighbours stay intact.
    function testFuzzDirtyBoolBytes(uint256 word) public {
        vm.store(scalarSmoke, bytes32(0), bytes32(word));
        vm.store(scalarRef, bytes32(0), bytes32(word));
        _scalarReads();
        _scalarSame(abi.encodeWithSignature("setB(bool)", true));
        _scalarReads();
    }

    function testFuzzScalarSpill(bool first, bool second) public {
        _same(spillSmoke, spillRef, abi.encodeWithSignature("setFirst(bool)", first), 3);
        _same(spillSmoke, spillRef, abi.encodeWithSignature("setSecond(bool)", second), 3);
        _same(spillSmoke, spillRef, abi.encodeWithSignature("getSecond()"), 3);
        assertEq(uint256(vm.load(spillSmoke, bytes32(uint256(1)))), second ? 1 : 0);
    }
}
