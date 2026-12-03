// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

type MyU8 is uint8;
type MyAddr is address;

enum Phase {
    Idle,
    Live,
    Done
}

interface INarrowCallee {
    function retBool() external returns (bool);
    function retBoolView() external view returns (bool);
    function retAddr() external returns (address);
    function retU8() external returns (uint8);
    function retU16() external returns (uint16);
    function retU128() external returns (uint128);
    function retI8() external returns (int8);
    function retI128() external returns (int128);
    function retB4() external returns (bytes4);
    function retB16() external returns (bytes16);
    function retNewtypeU8() external returns (MyU8);
    function retNewtypeAddr() external returns (MyAddr);
    function retUint256() external returns (uint256);
    function retBytes32() external returns (bytes32);
    function retTuple() external returns (bool, uint8, address);
    function retTupleView() external view returns (bool, uint8, address);
    function retTupleDiscard() external returns (bool, uint256);
    function retBoolWithBytes(bytes calldata payload) external returns (bool);
    function retTupleWithBytes(bytes calldata payload) external view returns (bool, address);
    function retEnum() external returns (Phase);
    function retEnumView() external view returns (Phase);
}

/// Configurable raw-returndata callee: returns arbitrary raw bytes or reverts with
/// configurable revert data on any selector.
contract RawReturnCallee {
    bytes internal reply;
    bool internal shouldRevert;
    bytes internal revertPayload;

    function setRawReply(bytes memory data) external {
        shouldRevert = false;
        reply = data;
    }

    function setWord(uint256 w0) external {
        shouldRevert = false;
        reply = abi.encodePacked(w0);
    }

    function setWords2(uint256 w0, uint256 w1) external {
        shouldRevert = false;
        reply = abi.encodePacked(w0, w1);
    }

    function setWords3(uint256 w0, uint256 w1, uint256 w2) external {
        shouldRevert = false;
        reply = abi.encodePacked(w0, w1, w2);
    }

    function setRevert(bytes memory payload) external {
        shouldRevert = true;
        revertPayload = payload;
    }

    fallback() external {
        if (shouldRevert) {
            bytes memory payload = revertPayload;
            assembly {
                revert(add(payload, 32), mload(payload))
            }
        }
        bytes memory data = reply;
        assembly {
            return(add(data, 32), mload(data))
        }
    }
}

/// Reference Solidity 0.8.x caller matching `Contracts.Smoke.NarrowReturnValidationSmoke`.
contract SolidityNarrowCaller {
    uint256 public settled;
    uint256 public lastWord;

    function callBool(INarrowCallee callee) external returns (bool) {
        bool ok = callee.retBool();
        if (ok) {
            settled = 1;
        } else {
            settled = 2;
        }
        return ok;
    }

    function callBoolView(INarrowCallee callee) external view returns (bool) {
        return callee.retBoolView();
    }

    function callAddr(INarrowCallee callee) external returns (address) {
        address a = callee.retAddr();
        settled = 3;
        lastWord = uint256(uint160(a));
        return a;
    }

    function callU8(INarrowCallee callee) external returns (uint8) {
        uint8 v = callee.retU8();
        settled = 4;
        lastWord = uint256(v);
        return v;
    }

    function callU16(INarrowCallee callee) external returns (uint16) {
        uint16 v = callee.retU16();
        settled = 5;
        return v;
    }

    function callU128(INarrowCallee callee) external returns (uint128) {
        uint128 v = callee.retU128();
        settled = 6;
        return v;
    }

    function callI8(INarrowCallee callee) external returns (int8) {
        int8 v = callee.retI8();
        settled = 7;
        return v;
    }

    function callI128(INarrowCallee callee) external returns (int128) {
        int128 v = callee.retI128();
        settled = 8;
        return v;
    }

    function callB4(INarrowCallee callee) external returns (bytes4) {
        bytes4 v = callee.retB4();
        settled = 9;
        return v;
    }

    function callB16(INarrowCallee callee) external returns (bytes16) {
        bytes16 v = callee.retB16();
        settled = 10;
        return v;
    }

    function callNewtypeU8(INarrowCallee callee) external returns (MyU8) {
        MyU8 v = callee.retNewtypeU8();
        settled = 12;
        return v;
    }

    function callNewtypeAddr(INarrowCallee callee) external returns (MyAddr) {
        MyAddr v = callee.retNewtypeAddr();
        settled = 13;
        return v;
    }

    function callUint256(INarrowCallee callee) external returns (uint256) {
        uint256 v = callee.retUint256();
        settled = 14;
        lastWord = v;
        return v;
    }

    function callBytes32(INarrowCallee callee) external returns (bytes32) {
        bytes32 v = callee.retBytes32();
        settled = 15;
        return v;
    }

    function callTuple(INarrowCallee callee) external returns (bool, uint8, address) {
        (bool ok, uint8 code, address who) = callee.retTuple();
        settled = 16;
        lastWord = uint256(code);
        return (ok, code, who);
    }

    function callTupleView(INarrowCallee callee) external view returns (bool, uint8, address) {
        return callee.retTupleView();
    }

    function callTupleDiscard(INarrowCallee callee) external returns (uint256) {
        (, uint256 x) = callee.retTupleDiscard();
        settled = 17;
        lastWord = x;
        return x;
    }

    function callBoolWithBytes(INarrowCallee callee, bytes calldata payload) external returns (bool) {
        bool ok = callee.retBoolWithBytes(payload);
        settled = 18;
        return ok;
    }

    function callTupleWithBytes(INarrowCallee callee, bytes calldata payload)
        external
        view
        returns (bool, address)
    {
        return callee.retTupleWithBytes(payload);
    }

    function callEnum(INarrowCallee callee) external returns (Phase) {
        Phase v = callee.retEnum();
        settled = 19;
        lastWord = uint256(v);
        return v;
    }

    function callEnumView(INarrowCallee callee) external view returns (Phase) {
        return callee.retEnumView();
    }

    function getSettled() external view returns (uint256) {
        return settled;
    }

    function getLastWord() external view returns (uint256) {
        return lastWord;
    }
}

/// Regression and differential fuzz tests for #3016: typed-interface calls returning narrow
/// static types revert with empty data on malformed return words, matching `solc` 0.8 bit-for-bit.
contract NarrowReturnValidationSmokeTest is Test, YulTestBase {
    address internal smoke;
    RawReturnCallee internal callee;
    SolidityNarrowCaller internal solRef;

    error CustomCalleeError(uint256 code);

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.NarrowReturnValidationSmoke",
            "NarrowReturnValidationSmoke",
            _smokeYulDir()
        );
        callee = new RawReturnCallee();
        solRef = new SolidityNarrowCaller();
    }

    function _smokeSettled() internal view returns (uint256) {
        (bool ok, bytes memory ret) = smoke.staticcall(abi.encodeWithSignature("getSettled()"));
        require(ok, "getSettled failed");
        return abi.decode(ret, (uint256));
    }

    function _assertParity(bytes memory callData) internal {
        uint256 snap = vm.snapshotState();
        (bool vOk, bytes memory vRet) = smoke.call(callData);
        uint256 vSettled = _smokeSettled();
        vm.revertToState(snap);

        (bool sOk, bytes memory sRet) = address(solRef).call(callData);
        uint256 sSettled = solRef.getSettled();
        vm.revertToState(snap);

        assertEq(vOk, sOk, "success mismatch vs solc");
        assertEq(vRet, sRet, "returndata mismatch vs solc");
        assertEq(vSettled, sSettled, "settled storage mismatch vs solc");
    }

    function _assertRevertsEmptyNoStateWrite(bytes memory callData) internal {
        uint256 beforeSettled = _smokeSettled();
        (bool vOk, bytes memory vRet) = smoke.call(callData);
        assertFalse(vOk, "verity should revert on dirty word");
        assertEq(vRet.length, 0, "verity should revert with empty data");
        assertEq(_smokeSettled(), beforeSettled, "post-call storage must not commit");

        (bool sOk, bytes memory sRet) = address(solRef).call(callData);
        assertFalse(sOk, "solc should revert on dirty word");
        assertEq(sRet.length, 0, "solc should revert with empty data");
        assertEq(solRef.getSettled(), beforeSettled, "solc storage must not commit");
    }

    function testDirtyBoolRevertsBeforeStorageWrite() public {
        uint256[4] memory dirty = [uint256(2), 0xff, uint256(1) << 255, type(uint256).max];
        for (uint256 i = 0; i < dirty.length; i++) {
            callee.setWord(dirty[i]);
            _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callBool(address)", address(callee)));
            _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callBoolView(address)", address(callee)));
            _assertRevertsEmptyNoStateWrite(
                abi.encodeWithSignature("callBoolWithBytes(address,bytes)", address(callee), hex"1234")
            );
        }
    }

    function testValidBoolMatchesSolc() public {
        callee.setWord(0);
        _assertParity(abi.encodeWithSignature("callBool(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBoolView(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBoolWithBytes(address,bytes)", address(callee), hex"cafe"));

        callee.setWord(1);
        _assertParity(abi.encodeWithSignature("callBool(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBoolView(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBoolWithBytes(address,bytes)", address(callee), hex"cafe"));
    }

    function testDirtyAddressRevertsAndValidSucceeds() public {
        callee.setWord(uint256(1) << 160);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callAddr(address)", address(callee)));
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callNewtypeAddr(address)", address(callee)));

        callee.setWord(type(uint256).max);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callAddr(address)", address(callee)));

        callee.setWord(uint256(uint160(address(0xabCDeF0123456789AbcdEf0123456789aBCDEF01))));
        _assertParity(abi.encodeWithSignature("callAddr(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callNewtypeAddr(address)", address(callee)));
    }

    function testDirtyAndValidUnsignedNarrowInts() public {
        callee.setWord(256);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callU8(address)", address(callee)));
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callNewtypeU8(address)", address(callee)));

        callee.setWord(255);
        _assertParity(abi.encodeWithSignature("callU8(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callNewtypeU8(address)", address(callee)));

        callee.setWord(65536);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callU16(address)", address(callee)));
        callee.setWord(65535);
        _assertParity(abi.encodeWithSignature("callU16(address)", address(callee)));

        callee.setWord(uint256(1) << 128);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callU128(address)", address(callee)));
        callee.setWord((uint256(1) << 128) - 1);
        _assertParity(abi.encodeWithSignature("callU128(address)", address(callee)));
    }

    function testDirtyAndValidSignedNarrowInts() public {
        // Dirty int8: 0x80 (not sign-extended), 0x0100, 0x00ff..ff
        uint256[3] memory dirtyI8 = [uint256(0x80), 0x0100, (uint256(1) << 248) - 1];
        for (uint256 i = 0; i < dirtyI8.length; i++) {
            callee.setWord(dirtyI8[i]);
            _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callI8(address)", address(callee)));
        }
        // Valid int8: 0, 127, -1 (0xff..ff), -128 (0xff..ff80)
        uint256[4] memory validI8 = [
            uint256(0),
            127,
            type(uint256).max,
            uint256(int256(type(int8).min))
        ];
        for (uint256 i = 0; i < validI8.length; i++) {
            callee.setWord(validI8[i]);
            _assertParity(abi.encodeWithSignature("callI8(address)", address(callee)));
        }

        // Dirty int128: 1 << 127 (not sign-extended), 1 << 128
        callee.setWord(uint256(1) << 127);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callI128(address)", address(callee)));
        callee.setWord(uint256(1) << 128);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callI128(address)", address(callee)));

        // Valid int128: -1, type(int128).min, type(int128).max
        callee.setWord(type(uint256).max);
        _assertParity(abi.encodeWithSignature("callI128(address)", address(callee)));
        callee.setWord(uint256(int256(type(int128).min)));
        _assertParity(abi.encodeWithSignature("callI128(address)", address(callee)));
        callee.setWord(uint256(int256(type(int128).max)));
        _assertParity(abi.encodeWithSignature("callI128(address)", address(callee)));
    }

    function testDirtyAndValidFixedBytes() public {
        // Dirty bytes4: non-zero trailing byte
        callee.setWord(uint256(bytes32(bytes4(0x12345678))) | 1);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callB4(address)", address(callee)));
        callee.setWord(uint256(bytes32(bytes4(0x12345678))));
        _assertParity(abi.encodeWithSignature("callB4(address)", address(callee)));

        // Dirty bytes16: non-zero trailing bit
        callee.setWord(uint256(bytes32(bytes16(0x0123456789abcdef0123456789abcdef))) | 1);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callB16(address)", address(callee)));
        callee.setWord(uint256(bytes32(bytes16(0x0123456789abcdef0123456789abcdef))));
        _assertParity(abi.encodeWithSignature("callB16(address)", address(callee)));
    }

    function _smokeLastWord() internal view returns (uint256) {
        (bool ok, bytes memory ret) = smoke.staticcall(abi.encodeWithSignature("getLastWord()"));
        require(ok, "getLastWord failed");
        return abi.decode(ret, (uint256));
    }

    function testEnumInRangeMatchesSolcAndOutOfRangeReverts() public {
        // Every member (0, 1, 2 = last) decodes, settles, and returns as solc does.
        for (uint256 m = 0; m < 3; m++) {
            callee.setWord(m);
            _assertParity(abi.encodeWithSignature("callEnum(address)", address(callee)));
            _assertParity(abi.encodeWithSignature("callEnumView(address)", address(callee)));
            uint256 snap = vm.snapshotState();
            (bool ok, bytes memory ret) =
                smoke.call(abi.encodeWithSignature("callEnum(address)", address(callee)));
            assertTrue(ok, "verity enum call should succeed on an in-range member");
            assertEq(abi.decode(ret, (uint256)), m, "verity enum call should return the member");
            assertEq(_smokeSettled(), 19, "verity enum call should settle");
            assertEq(_smokeLastWord(), m, "verity enum call should store the member ordinal");
            vm.revertToState(snap);
        }
        // Out of range: member count, small dirty values, high bits, all-ones.
        uint256[5] memory bad = [uint256(3), 4, 0xff, uint256(1) << 255, type(uint256).max];
        for (uint256 i = 0; i < bad.length; i++) {
            callee.setWord(bad[i]);
            _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callEnum(address)", address(callee)));
            _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callEnumView(address)", address(callee)));
        }
    }

    function testFuzzEnumParityVsSolc(uint256 rawWord) public {
        uint256 w = (rawWord % 2 == 0) ? (rawWord % 6) : rawWord;
        callee.setWord(w);
        _assertParity(abi.encodeWithSignature("callEnum(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callEnumView(address)", address(callee)));
    }

    function testFullWidthWordsUnchanged() public {
        uint256[4] memory words = [uint256(0), 2, uint256(1) << 200, type(uint256).max];
        for (uint256 i = 0; i < words.length; i++) {
            callee.setWord(words[i]);
            _assertParity(abi.encodeWithSignature("callUint256(address)", address(callee)));
            _assertParity(abi.encodeWithSignature("callBytes32(address)", address(callee)));
        }
    }

    function testTupleAndDiscardedSlotValidation() public {
        // Slot 0 clean, slot 1 dirty
        callee.setWords3(1, 256, uint256(uint160(address(0xBEEF))));
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callTuple(address)", address(callee)));
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callTupleView(address)", address(callee)));

        // Slot 0 & 1 clean, slot 2 dirty
        callee.setWords3(1, 42, (uint256(1) << 160) | 0xBEEF);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callTuple(address)", address(callee)));
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callTupleView(address)", address(callee)));

        // All slots clean
        callee.setWords3(1, 42, uint256(uint160(address(0xBEEF))));
        _assertParity(abi.encodeWithSignature("callTuple(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callTupleView(address)", address(callee)));

        // Discarded narrow slot 0 still validated!
        callee.setWords2(2, 999);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callTupleDiscard(address)", address(callee)));
        callee.setWords2(1, 999);
        _assertParity(abi.encodeWithSignature("callTupleDiscard(address)", address(callee)));

        // ABI-frame view tuple with Bytes argument
        callee.setWords2(1, (uint256(1) << 160) | 1);
        _assertRevertsEmptyNoStateWrite(
            abi.encodeWithSignature("callTupleWithBytes(address,bytes)", address(callee), hex"abcd")
        );
        callee.setWords2(1, uint256(uint160(address(0xCAFE))));
        _assertParity(
            abi.encodeWithSignature("callTupleWithBytes(address,bytes)", address(callee), hex"abcd")
        );
    }

    function testShortReturndataAndRevertBubbling() public {
        // Short returndata for single-word (0, 1, 31 bytes)
        callee.setRawReply(hex"");
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callBool(address)", address(callee)));
        callee.setRawReply(hex"01");
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callBool(address)", address(callee)));
        callee.setRawReply(new bytes(31));
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callBool(address)", address(callee)));

        // Short returndata for 3-word tuple (64 bytes < 96)
        callee.setWords2(1, 7);
        _assertRevertsEmptyNoStateWrite(abi.encodeWithSignature("callTuple(address)", address(callee)));

        // Callee revert bubbling: custom error, Error(string), empty revert
        callee.setRevert(abi.encodeWithSelector(CustomCalleeError.selector, 77));
        _assertParity(abi.encodeWithSignature("callBool(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callTuple(address)", address(callee)));

        callee.setRevert(abi.encodeWithSignature("Error(string)", "callee boom"));
        _assertParity(abi.encodeWithSignature("callAddr(address)", address(callee)));

        callee.setRevert(hex"");
        _assertParity(abi.encodeWithSignature("callI8(address)", address(callee)));
    }

    function testFuzzSingleWordParityVsSolc(uint256 rawWord) public {
        callee.setWord(rawWord);
        _assertParity(abi.encodeWithSignature("callBool(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBoolView(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callAddr(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callU8(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callU16(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callU128(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callI8(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callI128(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callB4(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callB16(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callNewtypeU8(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callNewtypeAddr(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callUint256(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBytes32(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callBoolWithBytes(address,bytes)", address(callee), hex"0102"));
        _assertParity(abi.encodeWithSignature("callEnum(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callEnumView(address)", address(callee)));
    }

    function testFuzzTupleParityVsSolc(uint256 w0, uint256 w1, uint256 w2) public {
        // Bias some inputs toward valid values so fuzz hits both valid and partially-dirty tuples.
        uint256 a0 = (w0 % 3 == 0) ? (w0 & 1) : w0;
        uint256 a1 = (w1 % 3 == 0) ? (w1 & 0xff) : w1;
        uint256 a2 = (w2 % 3 == 0) ? (w2 & ((uint256(1) << 160) - 1)) : w2;
        callee.setWords3(a0, a1, a2);
        _assertParity(abi.encodeWithSignature("callTuple(address)", address(callee)));
        _assertParity(abi.encodeWithSignature("callTupleView(address)", address(callee)));

        callee.setWords2(a0, w1);
        _assertParity(abi.encodeWithSignature("callTupleDiscard(address)", address(callee)));
        callee.setWords2(a0, a2);
        _assertParity(abi.encodeWithSignature("callTupleWithBytes(address,bytes)", address(callee), hex"ff"));
    }
}
