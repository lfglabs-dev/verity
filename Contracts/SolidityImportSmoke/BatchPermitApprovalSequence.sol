// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

interface IBatchTypes {
    enum Kind {
        ALPHA,
        BETA,
        GAMMA,
        DELTA
    }

    enum Mode {
        DIRECT,
        DELEGATED,
        CAPPED
    }

    struct Item {
        uint256 a;
        uint256 b;
        address owner;
        address spender;
        Kind kind;
        bytes data;
    }

    struct PayloadSpec {
        uint256 limit;
        bool active;
        Mode mode;
    }
}

library BatchPermitHelper {
    error EmptyBatch();
    error BatchExpired(uint256 deadline, uint256 currentTime);
    error InvalidItemGroup(uint256 groupId);
    error InvalidItemOwner(address owner);

    bytes32 internal constant ITEM_TYPEHASH =
        keccak256("Item(uint256 a,uint256 b,address owner,address spender,uint8 kind,bytes data)");

    bytes32 internal constant BATCH_TYPEHASH = keccak256(
        "Batch(Item[] items,uint256 nonce,uint256 deadline)"
        "Item(uint256 a,uint256 b,address owner,address spender,uint8 kind,bytes data)"
    );

    function toTypedDataHash(bytes32 domainSeparator, bytes32 structHash) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked(hex"1901", domainSeparator, structHash));
    }

    struct NonceStorage {
        mapping(uint256 => mapping(address => uint256)) nonces;
    }

    bytes32 internal constant NONCE_STORAGE_SLOT =
        0x7a16a46d94261c7517cc8ff89f61c0ce93598e3c849801011dee649a6a557d00;

    function _getNonceStorage() internal pure returns (NonceStorage storage $) {
        assembly {
            $.slot := NONCE_STORAGE_SLOT
        }
    }

    function executeBatch(
        IBatchTypes.Item[] calldata items,
        uint256 deadline,
        bytes32 domainSeparator
    ) internal returns (bytes32 digest, uint256 totalWeight) {
        require(items.length != 0, EmptyBatch());
        require(block.timestamp <= deadline, BatchExpired(deadline, block.timestamp));

        uint256 groupId = items[0].a;
        address owner = items[0].owner;

        digest = toTypedDataHash(
            domainSeparator,
            keccak256(
                abi.encode(
                    BATCH_TYPEHASH,
                    _hashItems(items, groupId, owner),
                    _useNonce(groupId, owner),
                    deadline
                )
            )
        );

        for (uint256 i = 0; i < items.length; ++i) {
            totalWeight += _scoreItem(items[i]);
        }
    }

    function hashItemsUnchecked(IBatchTypes.Item[] calldata items) internal pure returns (bytes32) {
        bytes32[] memory hashes = new bytes32[](items.length);
        for (uint256 i = 0; i < items.length; ++i) {
            hashes[i] = _hashItem(items[i]);
        }
        return keccak256(abi.encodePacked(hashes));
    }

    function _useNonce(uint256 groupId, address owner) private returns (uint256 used) {
        unchecked {
            used = _getNonceStorage().nonces[groupId][owner]++;
        }
    }

    function _hashItems(IBatchTypes.Item[] calldata items, uint256 groupId, address owner)
        private
        pure
        returns (bytes32)
    {
        bytes32[] memory hashes = new bytes32[](items.length);
        for (uint256 i = 0; i < items.length; ++i) {
            require(items[i].a == groupId, InvalidItemGroup(items[i].a));
            require(items[i].owner == owner, InvalidItemOwner(items[i].owner));
            hashes[i] = _hashItem(items[i]);
        }
        return keccak256(abi.encodePacked(hashes));
    }

    function _hashItem(IBatchTypes.Item calldata item) private pure returns (bytes32) {
        return keccak256(
            abi.encode(
                ITEM_TYPEHASH,
                item.a,
                item.b,
                item.owner,
                item.spender,
                uint8(item.kind),
                keccak256(item.data)
            )
        );
    }

    function _scoreItem(IBatchTypes.Item calldata item) private pure returns (uint256) {
        if (item.kind == IBatchTypes.Kind.ALPHA) {
            (uint256 amount, bool flag, IBatchTypes.Mode mode) =
                abi.decode(item.data, (uint256, bool, IBatchTypes.Mode));
            return amount + (flag ? 10 : 0) + uint256(uint8(mode));
        }
        if (item.kind == IBatchTypes.Kind.BETA) {
            (uint128 cap, uint64 expiry) = abi.decode(item.data, (uint128, uint64));
            return uint256(cap) + uint256(expiry);
        }
        if (item.kind == IBatchTypes.Kind.GAMMA) {
            IBatchTypes.PayloadSpec memory spec = abi.decode(item.data, (IBatchTypes.PayloadSpec));
            return spec.limit + (spec.active ? 100 : 0) + uint256(uint8(spec.mode)) * 7;
        }
        return uint256(keccak256(item.data)) & 0xffff;
    }
}

contract BatchPermitApprovalFixture is IBatchTypes {
    bytes32 private constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");

    struct DomainStorage {
        bytes32 hashedName;
        bytes32 hashedVersion;
        string name;
        string version;
    }

    // keccak256(abi.encode(uint256(keccak256("verity.test.EIP712")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant DOMAIN_STORAGE_SLOT =
        0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00;

    bytes32 private _lastDigest;
    uint256 private _lastCount;
    uint256 private _lastWeight;

    function _getDomainStorage() private pure returns (DomainStorage storage $) {
        assembly {
            $.slot := DOMAIN_STORAGE_SLOT
        }
    }

    function _domainName() internal view returns (string memory) {
        DomainStorage storage $ = _getDomainStorage();
        return $.name;
    }

    function _domainVersion() internal view returns (string memory) {
        DomainStorage storage $ = _getDomainStorage();
        return $.version;
    }

    function _domainSeparatorV4() internal view returns (bytes32) {
        return keccak256(
            abi.encode(
                DOMAIN_TYPEHASH,
                keccak256(bytes(_domainName())),
                keccak256(bytes(_domainVersion())),
                block.chainid,
                address(this)
            )
        );
    }

    function setDomain(string calldata name_, string calldata version_) external {
        DomainStorage storage $ = _getDomainStorage();
        $.name = name_;
        $.version = version_;
    }

    function corruptNameSlot(uint256 rawWord) external {
        bytes32 slot = bytes32(uint256(DOMAIN_STORAGE_SLOT) + 2);
        assembly {
            sstore(slot, rawWord)
        }
    }

    function domainSeparator() external view returns (bytes32) {
        return _domainSeparatorV4();
    }

    function hashTypedData(bytes32 structHash) external view returns (bytes32) {
        return BatchPermitHelper.toTypedDataHash(_domainSeparatorV4(), structHash);
    }

    function permitBatch(Item[] calldata items, uint256 deadline)
        external
        returns (bytes32 digest, uint256 totalWeight)
    {
        (digest, totalWeight) = BatchPermitHelper.executeBatch(items, deadline, _domainSeparatorV4());
        _lastDigest = digest;
        _lastCount = items.length;
        _lastWeight = totalWeight;
    }

    function hashItemsOnly(Item[] calldata items) external pure returns (bytes32) {
        return BatchPermitHelper.hashItemsUnchecked(items);
    }

    function hashEmptyBytes32() external pure returns (bytes32) {
        bytes32[] memory empty = new bytes32[](0);
        return keccak256(abi.encodePacked(empty));
    }

    function packedBytes32Probe(uint256 len, uint256 writeIdx, bytes32 val) external pure returns (bytes32) {
        bytes32[] memory arr = new bytes32[](len);
        arr[writeIdx] = val;
        return keccak256(abi.encodePacked(arr));
    }

    function hashCalldataBytes32(bytes32[] calldata xs) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(xs));
    }

    function readState(uint256 groupId, address owner)
        external
        view
        returns (bytes32 lastDigest, uint256 lastCount, uint256 lastWeight, uint256 nonce)
    {
        return (_lastDigest, _lastCount, _lastWeight, BatchPermitHelper._getNonceStorage().nonces[groupId][owner]);
    }
}
