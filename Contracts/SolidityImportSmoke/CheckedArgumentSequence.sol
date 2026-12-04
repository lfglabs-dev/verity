// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ICheckedRelay {
    function echo(uint256 left, uint256 right) external view returns (uint256);
    function echoBytes(bytes calldata data, uint256 value) external view returns (uint256);
    function notify(uint256 left, uint256 right) external;
}

interface ISelectorTable {
    function opAlpha(uint256 x) external;
    function opBeta(uint256 x) external;
    function opGamma(uint256 x) external;
    function opDelta(uint256 x) external;
}

library DigestHelper {
    function combine(bytes32 domain, bytes32 bodyHash) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked(hex"1901", domain, bodyHash));
    }
}

library ScalarCast {
    error ValueTooWide(uint256 value);

    function toUint104(uint256 value) internal pure returns (uint104) {
        require(value <= type(uint104).max, ValueTooWide(value));
        return uint104(value);
    }
}

/// External-call, event and custom-error arguments whose expressions can revert or read
/// storage. solc evaluates an argument list left to right before ABI-encoding the call or
/// the log, so a guard in one argument reverts before any later argument runs.
contract CheckedArgumentFixture {
    using ScalarCast for uint256;

    enum SelSlot {
        S0,
        S1,
        S2,
        S3
    }

    struct Entry {
        uint256 weight;
    }

    struct OwnerTicket {
        address owner;
        uint256 tag;
    }

    bytes16 internal constant PACKED_SELECTORS = bytes16(
        uint128(uint32(ISelectorTable.opAlpha.selector)) << 96
            | uint128(uint32(ISelectorTable.opBeta.selector)) << 64
            | uint128(uint32(ISelectorTable.opGamma.selector)) << 32
            | uint128(uint32(ISelectorTable.opDelta.selector))
    );
    bytes1 internal constant B1_CONST = 0xab;
    bytes3 internal constant B3_CONST = 0x112233;
    bytes31 internal constant B31_CONST = bytes31(uint248(0xdeadbeef));
    bytes32 internal constant DIGEST_TYPEHASH =
        keccak256("Ticket(bytes32 payloadHash,uint256 nonce,uint256 deadline)");

    uint256 internal total;
    Entry internal entry;
    mapping(address => uint256) internal nonces;

    error FieldTooSmall(uint256 field);
    error PairOrder(uint256 first, uint256 second);
    error EntryMismatch(uint256 storedWeight, uint256 expectedWeight);
    error OwnerMismatch(address actual);
    event Measured(uint256 sum, uint256 difference);
    event Marker(uint256 tag);
    event Synced(uint256 sum, uint256 diff);

    /// A checked library downcast and a checked subtraction inside a staticcall's arguments.
    function callChecked(address target, uint256 value, uint256 other) external returns (uint256) {
        uint256 result = ICheckedRelay(target).echo(uint256(value.toUint104()), other - 1);
        total = result;
        return result;
    }

    /// Checked arithmetic inside an external call's arguments: the overflow must revert
    /// before the call executes.
    function callOverflow(address target, uint256 value) external returns (uint256) {
        uint256 result = ICheckedRelay(target).echo(value + 1, value);
        total = result;
        return result;
    }

    /// A checked library downcast beside a dynamic bytes parameter, which takes the encoded
    /// argument path rather than the scalar word path.
    function callDynamic(address target, bytes calldata data, uint256 value) external returns (uint256) {
        uint256 result = ICheckedRelay(target).echoBytes(data, uint256(value.toUint104()));
        total = result;
        return result;
    }

    /// A checked library downcast and checked addition inside a void external call's arguments.
    function callVoid(address target, uint256 value, uint256 other) external {
        ICheckedRelay(target).notify(uint256(value.toUint104()), other + 1);
    }

    /// Checked scalar arithmetic and a storage member read as event arguments.
    function emitMeasured(uint256 left, uint256 right) external {
        emit Measured(left + right, entry.weight - left);
    }

    /// A checked expression and a storage member read as a custom-error argument.
    function revertField(uint256 floorValue) external view {
        revert FieldTooSmall(entry.weight + floorValue);
    }

    /// A named custom-error argument reading a storage struct member.
    function revertNamedField() external view {
        revert FieldTooSmall({field: entry.weight});
    }

    /// Effectful external-call argument evaluation: `(a, a++)` passes `(a, a)` left-to-right
    /// and leaves `a` incremented by 1.
    function callEffectfulPost(address target, uint256 a) external returns (uint256, uint256) {
        uint256 result = ICheckedRelay(target).echo(a, a++);
        total = result;
        return (result, a);
    }

    /// Effectful external-call argument evaluation: `(a, ++a)` passes `(a, a + 1)`.
    function callEffectfulPre(address target, uint256 a) external returns (uint256, uint256) {
        uint256 result = ICheckedRelay(target).echo(a, ++a);
        total = result;
        return (result, a);
    }

    /// Effectful custom-error argument snapshot: `revert PairOrder(a, ++a)` reports `(a, a + 1)`.
    function revertEffectful(uint256 a) external pure {
        revert PairOrder(a, ++a);
    }

    /// Eager `require(cond, E(args))` error-argument evaluation: `++a` runs even when `ok` holds.
    function requireEffectful(bool ok, uint256 a) external pure returns (uint256) {
        require(ok, PairOrder(a, ++a));
        return a;
    }

    /// Seed the storage struct member for concrete execution checks.
    function seedWeight(uint256 w) external {
        entry.weight = w;
    }

    /// Packed `bytes16` selector-table constant shifted by enum index and narrowed to `bytes4`.
    function selectPackedSelector(SelSlot slot) external pure returns (bytes4) {
        return bytes4(PACKED_SELECTORS << (uint8(slot) * 32));
    }

    /// Representative `bytes1`/`bytes3`/`bytes31` constants with left-aligned shifts and casts.
    function shiftFixedBytesConsts(uint8 shiftAmt) external pure returns (bytes4, bytes8, bytes32) {
        bytes4 a = bytes4(B3_CONST);
        bytes8 b = bytes8(B1_CONST) >> (shiftAmt % 8);
        bytes32 c = bytes32(B31_CONST << (shiftAmt % 8));
        return (a, b, c);
    }

    /// Storage struct member in a named custom-error argument on `require`.
    function requireNamedStorageMember(uint256 expected) external view {
        require(
            expected == entry.weight,
            EntryMismatch({storedWeight: entry.weight, expectedWeight: expected})
        );
    }

    /// Calldata struct member in a named custom-error argument on `require`.
    function requireNamedCalldataMember(OwnerTicket calldata ticket, address expected) external pure {
        require(ticket.owner == expected, OwnerMismatch({actual: ticket.owner}));
    }

    /// Eager `require(ok, E(x + 1))` evaluates `x + 1` even when `ok` holds.
    function requireEagerChecked(bool ok, uint256 x) external pure returns (uint256) {
        require(ok, FieldTooSmall(x + 1));
        return x;
    }

    /// Lazy `if (!ok) revert E(x + 1)` evaluates `x + 1` only when `ok` is false.
    function ifRevertLazyChecked(bool ok, uint256 x) external pure returns (uint256) {
        if (!ok) {
            revert FieldTooSmall(x + 1);
        }
        return x;
    }

    /// Named event arguments with checked arithmetic; overflow/underflow panics before any log.
    function emitNamedChecked(uint256 left, uint256 right) external {
        emit Marker(1);
        emit Synced({sum: left + right, diff: entry.weight - left});
    }

    function _consumeNonce(address actor) internal returns (uint256 current) {
        unchecked {
            current = nonces[actor]++;
        }
    }

    /// Stateful internal helper nested inside a named-argument library call; nonce increments once.
    function hashWithNamedNestedNonce(
        bytes32 domain,
        bytes32 payloadHash,
        address actor,
        uint256 deadline
    ) external returns (bytes32) {
        return DigestHelper.combine({
            domain: domain,
            bodyHash: keccak256(abi.encode(DIGEST_TYPEHASH, payloadHash, _consumeNonce(actor), deadline))
        });
    }

    function nonceOf(address actor) external view returns (uint256) {
        return nonces[actor];
    }

    function read() external view returns (uint256, uint256) {
        return (total, entry.weight);
    }
}
