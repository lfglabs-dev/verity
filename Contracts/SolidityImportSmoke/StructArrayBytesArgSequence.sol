// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// A calldata struct whose first member is an array of structs with scalar, `address`, `enum`
// and `bytes` members, re-encoded whole as a typed external call argument beside the
// struct's scalar and `bytes` members: through an internal helper, inside `try ... {} catch
// {}` and as a statement (a failed call forwards its return data). The registry records the
// hash and size of the calldata it receives, so the re-encoding is compared byte for byte,
// and reverts on demand. Malformed calldata (offsets out of range or backwards, dirty
// addresses, out-of-range enums, truncated payloads) reaches the encoder's checks.

interface IGrantRegistry {
    enum Kind {
        Pledge,
        Unpledge,
        Borrow,
        Repay
    }

    struct Grant {
        uint256 setId;
        uint256 reserveId;
        address owner;
        address spender;
        Kind kind;
        bytes data;
    }

    function submit(Grant[] calldata grants, uint256 deadline, bytes calldata signature) external;
}

contract GrantRegistry {
    uint256 private calls;
    bytes32 private lastHash;
    uint256 private lastSize;

    event Submitted(uint256 size, bytes data);

    function submit(IGrantRegistry.Grant[] calldata, uint256 deadline, bytes calldata) external {
        if (deadline == 13) revert("registry refused");
        calls += 1;
        lastHash = keccak256(msg.data);
        lastSize = msg.data.length;
        emit Submitted(msg.data.length, msg.data);
    }
}

contract StructArrayBytesArgFixture {
    struct Bundle {
        IGrantRegistry.Grant[] grants;
        uint256 deadline;
        bytes signature;
    }

    struct Outer {
        uint256 tag;
        Bundle bundle;
    }

    IGrantRegistry private registry;
    uint256 private applied;
    uint256 private failed;

    function setRegistry(address r) external {
        registry = IGrantRegistry(r);
    }

    function _apply(Bundle calldata bundle) internal {
        try registry.submit({grants: bundle.grants, deadline: bundle.deadline, signature: bundle.signature}) {
            applied += 1;
        } catch {
            failed += 1;
        }
    }

    function applyTry(uint256 tag, Bundle calldata bundle) external payable {
        _apply(bundle);
        applied += tag;
    }

    function applyDirect(Bundle calldata bundle) external {
        registry.submit(bundle.grants, bundle.deadline, bundle.signature);
        applied += 7;
    }

    function applyNested(Outer calldata outer) external {
        registry.submit(outer.bundle.grants, outer.tag, outer.bundle.signature);
    }

    function count(Bundle calldata bundle) external pure returns (uint256) {
        return bundle.grants.length;
    }

    enum Mode {
        Plain,
        Bundled
    }

    struct Plain {
        address token;
        uint256 value;
        uint8 v;
        bytes32 r;
    }

    // The bundle decoded into memory from a nested `bytes` payload, then re-encoded.
    function onCallback(address, bytes calldata data) external {
        (Mode mode, bytes memory payload) = abi.decode(data, (Mode, bytes));
        if (mode == Mode.Plain) {
            Plain memory p = abi.decode(payload, (Plain));
            applied += p.value % 1000 + p.v;
        } else {
            Bundle memory bundle = abi.decode(payload, (Bundle));
            try registry.submit({grants: bundle.grants, deadline: bundle.deadline, signature: bundle.signature}) {
                applied += 1;
            } catch {
                failed += 1;
            }
        }
    }

    function decodeDirect(bytes memory payload) external {
        Bundle memory bundle = abi.decode(payload, (Bundle));
        registry.submit(bundle.grants, bundle.deadline, bundle.signature);
        applied += bundle.signature.length + bundle.grants.length * 100;
    }

    function read() external view returns (address, uint256, uint256) {
        return (address(registry), applied, failed);
    }
}

contract StructArrayBytesArgUnsupported {
    struct Bundle {
        IGrantRegistry.Grant[] grants;
        uint256 deadline;
        bytes signature;
    }

    IGrantRegistry private registry;

    function _copy(Bundle memory bundle) internal {
        registry.submit(bundle.grants, bundle.deadline, bundle.signature);
    }

    function viaMemory(Bundle calldata bundle) external {
        _copy(bundle);
    }

    function memoryParam(Bundle memory bundle) external pure returns (uint256) {
        return bundle.deadline;
    }

    function element(Bundle calldata bundle) external pure returns (uint256) {
        return bundle.grants[0].setId;
    }

    function rootArray(IGrantRegistry.Grant[] calldata grants) external pure returns (uint256) {
        return grants.length;
    }

    function encodeWhole(Bundle calldata bundle) external pure returns (bytes32) {
        return keccak256(abi.encode(bundle));
    }
}
