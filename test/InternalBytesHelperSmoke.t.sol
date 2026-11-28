// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

interface IVenues {
    function counterparty(uint8 kind, bytes calldata p) external view returns (address);
    function tokens(uint8 kind, bytes calldata p) external view returns (address, address);
}

interface ISafe {
    function execTransactionFromModuleReturnData(address to, uint256 value, bytes calldata data, uint8 operation)
        external
        returns (bool success, bytes memory returnData);
}

/// A view callee whose answers hash its own address and its exact calldata, so the caller's
/// result pins both the call target and every byte sent (view calls are STATICCALLs, which
/// cannot record).
contract HashingVenues {
    fallback(bytes calldata) external returns (bytes memory) {
        bytes32 h = keccak256(abi.encodePacked(address(this), msg.data));
        if (msg.sig == IVenues.counterparty.selector) {
            return abi.encode(address(uint160(uint256(h))));
        }
        return abi.encode(address(uint160(uint256(h))), address(uint160(uint256(h) >> 96)));
    }
}

/// Records the calldata of every call; answers with raw bytes.
contract RecordingSafe {
    bytes public lastData;
    uint256 public calls;
    bytes internal answer;

    function setAnswer(bytes memory a) external {
        answer = a;
    }

    fallback(bytes calldata) external returns (bytes memory) {
        lastData = msg.data;
        calls += 1;
        return answer;
    }
}

/// Checks InternalBytesHelperSmoke: internal helpers taking an interface receiver and words
/// beside a forwarded `Bytes`, called with immutables, a local and a constant. The calls reach
/// the immutable targets with Solidity's `abi.encodeCall` / `abi.encodeWithSelector` calldata.
contract InternalBytesHelperSmokeTest is Test, YulTestBase {
    address internal smoke;
    HashingVenues internal venues;
    RecordingSafe internal safe;

    uint8 internal constant FALLBACK_KIND = 5;
    bytes4 internal constant SWAP_SELECTOR = bytes4(0x8c973081);

    function setUp() public {
        venues = new HashingVenues();
        safe = new RecordingSafe();
        _ensureVerityModuleYul(
            "Contracts.Smoke.InternalBytesHelperSmoke", "InternalBytesHelperSmoke", _smokeYulDir()
        );
        string memory path = string.concat(_smokeYulDir(), "/InternalBytesHelperSmoke.yul");
        smoke = _deploy(bytes.concat(_compileYul(path), abi.encode(address(venues), address(safe))));
        require(smoke != address(0), "deploy failed");
    }

    function _pattern(uint256 n, uint8 seed) internal pure returns (bytes memory b) {
        b = new bytes(n);
        for (uint256 i = 0; i < n; i++) {
            b[i] = bytes1(uint8(seed + i));
        }
    }

    function _lengths() internal pure returns (uint256[4] memory) {
        return [uint256(0), 1, 32, 33];
    }

    function _venuesHash(bytes memory data) internal view returns (bytes32) {
        return keccak256(abi.encodePacked(address(venues), data));
    }

    function _venueSwap(uint8 kind, bytes memory p, uint256 amt) internal returns (bool, bytes memory) {
        return smoke.call(abi.encodeWithSignature("venueSwap(uint8,bytes,uint256)", kind, p, amt));
    }

    function testCalldataReachesImmutableTargetsAsSolidity() public {
        uint256[4] memory ns = _lengths();
        safe.setAnswer(abi.encode(true, abi.encode(uint256(777))));
        for (uint256 i = 0; i < ns.length; i++) {
            bytes memory p = _pattern(ns[i], 0x41);
            (bool ok, bytes memory out) = _venueSwap(2, p, 9);
            assertTrue(ok, "venueSwap reverted");
            (address cp, address tIn, address tOut, uint256 w) =
                abi.decode(out, (address, address, address, uint256));

            // `venueCounterparty venuesImm kind p`: the immutable target hashed this calldata.
            bytes32 h = _venuesHash(abi.encodeCall(IVenues.counterparty, (2, p)));
            assertEq(cp, address(uint160(uint256(h))), "counterparty calldata");

            // `venueTokens venuesImm fallbackKind p`: the constant reaches the callee.
            h = _venuesHash(abi.encodeCall(IVenues.tokens, (FALLBACK_KIND, p)));
            assertEq(tIn, address(uint160(uint256(h))), "tokens calldata (first)");
            assertEq(tOut, address(uint160(uint256(h) >> 96)), "tokens calldata (second)");

            // `venueSwapVia safeImm venuesImm kind p val` with the local `val := amt + 1`.
            bytes memory payload = abi.encodeWithSelector(SWAP_SELECTOR, uint8(2), p, uint256(10));
            assertEq(
                safe.lastData(),
                abi.encodeCall(ISafe.execTransactionFromModuleReturnData, (address(venues), 0, payload, 0)),
                "safe calldata"
            );
            assertEq(w, 777, "bytesWord ret 0");
            assertEq(safe.calls(), i + 1, "one call per venueSwap, to the immutable safe");
        }
    }

    function testInnerCallFailureRevertsWithItsData() public {
        bytes memory reason = _pattern(33, 0xd1);
        safe.setAnswer(abi.encode(false, reason));
        (bool ok, bytes memory out) = _venueSwap(2, _pattern(33, 0x41), 9);
        assertFalse(ok, "venueSwap must revert");
        assertEq(out, reason, "revertBytes data");
    }
}
