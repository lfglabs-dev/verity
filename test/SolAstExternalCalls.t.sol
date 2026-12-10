// SPDX-License-Identifier: MIT
pragma solidity >=0.8.33;
import "forge-std/Test.sol";

/// What a high-level external call does on each failure, as SolAST models it
/// (`SolStmt.extCall`, `CERT_DESIGN.md` §10.6). Run with via-IR (the default profile).
interface IOracle {
    function price() external view returns (uint256);
    function quote(uint256 a, uint256 b) external view returns (uint256 lo, uint256 hi);
    function isLive(address who) external view returns (bool);
    function ownerOf(uint256 id) external view returns (address);
}

interface IRegistry {
    function set(uint256 x) external;
}

/// Callee whose answer is the raw bytes it is configured with.
contract Scripted {
    bytes public answer;
    bool public fails;
    uint256 public lastSet;
    function configure(bytes memory a, bool f) external { answer = a; fails = f; }
    fallback() external {
        bytes memory a = answer;
        if (fails) { assembly { revert(add(a, 32), mload(a)) } }
        if (msg.sig == IRegistry.set.selector) { lastSet = abi.decode(msg.data[4:], (uint256)); }
        assembly { return(add(a, 32), mload(a)) }
    }
}

contract Caller {
    function readPrice(address o) external view returns (uint256) { return IOracle(o).price(); }
    function readQuote(address o, uint256 a, uint256 b) external view returns (uint256, uint256) {
        (uint256 lo, uint256 hi) = IOracle(o).quote(a, b);
        return (lo, hi);
    }
    function readLive(address o, address who) external view returns (bool) {
        return IOracle(o).isLive(who);
    }
    function readOwner(address o, uint256 id) external view returns (address) {
        return IOracle(o).ownerOf(id);
    }
    function setRemote(address r, uint256 x) external { IRegistry(r).set(x); }
}

contract SolAstExternalCallsTest is Test {
    Caller c;
    Scripted s;
    address eoa = address(0xBEEF);

    function setUp() public { c = new Caller(); s = new Scripted(); }

    function run(bytes memory callData) internal returns (bool ok, bytes memory ret) {
        (ok, ret) = address(c).call(callData);
    }

    /// Callee reverts with data: the caller reverts with exactly those bytes.
    function testRevertPassThrough() public {
        bytes memory payload = hex"deadbeef0102";
        s.configure(payload, true);
        (bool ok, bytes memory ret) = run(abi.encodeCall(Caller.readPrice, (address(s))));
        assertFalse(ok); assertEq(ret, payload);
        (ok, ret) = run(abi.encodeCall(Caller.setRemote, (address(s), 7)));
        assertFalse(ok); assertEq(ret, payload);
        (ok, ret) = run(abi.encodeCall(Caller.readQuote, (address(s), 1, 2)));
        assertFalse(ok); assertEq(ret, payload);
    }

    /// Callee returns fewer bytes than the return types need: empty revert.
    function testShortReturn() public {
        s.configure(new bytes(31), false);
        (bool ok, bytes memory ret) = run(abi.encodeCall(Caller.readPrice, (address(s))));
        assertFalse(ok); assertEq(ret.length, 0);
        s.configure(new bytes(63), false);
        (ok, ret) = run(abi.encodeCall(Caller.readQuote, (address(s), 1, 2)));
        assertFalse(ok); assertEq(ret.length, 0);
    }

    /// Extra returned bytes are ignored.
    function testLongReturn() public {
        s.configure(abi.encode(uint256(42), uint256(43)), false);
        (bool ok, bytes memory ret) = run(abi.encodeCall(Caller.readPrice, (address(s))));
        assertTrue(ok); assertEq(abi.decode(ret, (uint256)), 42);
    }

    /// Target without code. A call with return values has no code-size check: the empty
    /// return data fails the decoder (empty revert). A call without return values checks the
    /// code size and reverts with empty data.
    function testNoCode() public {
        (bool ok, bytes memory ret) = run(abi.encodeCall(Caller.readPrice, (eoa)));
        assertFalse(ok); assertEq(ret.length, 0);
        (ok, ret) = run(abi.encodeCall(Caller.setRemote, (eoa, 7)));
        assertFalse(ok); assertEq(ret.length, 0);
    }

    /// A void call to a contract that returns nothing succeeds; one that returns data succeeds too.
    function testVoidCall() public {
        s.configure("", false);
        (bool ok, ) = run(abi.encodeCall(Caller.setRemote, (address(s), 7)));
        assertTrue(ok); assertEq(s.lastSet(), 7);
        s.configure(abi.encode(uint256(1)), false);
        (ok, ) = run(abi.encodeCall(Caller.setRemote, (address(s), 8)));
        assertTrue(ok); assertEq(s.lastSet(), 8);
    }

    /// Decoded value out of range: `bool` other than 0/1 and `address` with high bits set
    /// revert with empty data; in-range values are returned unchanged.
    function testRangeValidation() public {
        s.configure(abi.encode(uint256(2)), false);
        (bool ok, bytes memory ret) = run(abi.encodeCall(Caller.readLive, (address(s), eoa)));
        assertFalse(ok); assertEq(ret.length, 0);
        s.configure(abi.encode(uint256(1)), false);
        (ok, ret) = run(abi.encodeCall(Caller.readLive, (address(s), eoa)));
        assertTrue(ok); assertEq(abi.decode(ret, (bool)), true);
        s.configure(abi.encode(uint256(1) << 160), false);
        (ok, ret) = run(abi.encodeCall(Caller.readOwner, (address(s), 3)));
        assertFalse(ok); assertEq(ret.length, 0);
        s.configure(abi.encode(uint256(0xBEEF)), false);
        (ok, ret) = run(abi.encodeCall(Caller.readOwner, (address(s), 3)));
        assertTrue(ok); assertEq(abi.decode(ret, (address)), eoa);
    }

    /// Two returned words are decoded in order.
    function testTwoWords() public {
        s.configure(abi.encode(uint256(5), uint256(6)), false);
        (bool ok, bytes memory ret) = run(abi.encodeCall(Caller.readQuote, (address(s), 1, 2)));
        assertTrue(ok);
        (uint256 lo, uint256 hi) = abi.decode(ret, (uint256, uint256));
        assertEq(lo, 5); assertEq(hi, 6);
    }
}
