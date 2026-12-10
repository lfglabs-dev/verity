// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// An OpenZeppelin 5 `AccessManaged` reproducer: the ERC-7201 `AccessManagedStorage`, the
/// `restricted` modifier (`_checkCanCall(_msgSender(), _msgData())`) and `AuthorityUtils`
/// are inlined verbatim from OpenZeppelin Contracts 5.3 (MIT), so the imported model and
/// SolidCore's lowering have the shape of any contract built on `AccessManagedUpgradeable`.
/// The guarded writers update a packed `bool` lane and a whole-word `uint256` of an ERC-7201
/// vault struct.

interface IAuthority {
    function canCall(address caller, address target, bytes4 selector) external view returns (bool allowed);
}

interface IAccessManager {
    function consumeScheduledOp(address caller, bytes calldata data) external;
}

interface IBalanceOf {
    function balanceOf(address account) external view returns (uint256);
}

library AuthorityUtils {
    function canCallWithDelay(
        address authority,
        address caller,
        address target,
        bytes4 selector
    ) internal view returns (bool immediate, uint32 delay) {
        bytes memory data = abi.encodeCall(IAuthority.canCall, (caller, target, selector));

        assembly ("memory-safe") {
            mstore(0x00, 0x00)
            mstore(0x20, 0x00)

            if staticcall(gas(), authority, add(data, 0x20), mload(data), 0x00, 0x40) {
                immediate := mload(0x00)
                delay := mload(0x20)

                // If delay does not fit in a uint32, return 0 (no delay)
                // equivalent to: if gt(delay, 0xFFFFFFFF) { delay := 0 }
                delay := mul(delay, iszero(shr(32, delay)))
            }
        }
    }
}

library FlagLib {
    function setBit(mapping(uint32 => uint256) storage self, uint32 id, uint8 bitIdx, bool allowed) internal {
        uint256 data = self[id];
        uint256 bit = uint256(1) << uint256(bitIdx);
        self[id] = uint256(allowed ? (data | bit) : (data & ~bit));
    }
}

library BucketLib {
    struct Bucket {
        uint104 available;
        uint32 updatedAt;
    }

    function setAvailable(Bucket storage self, uint104 available) internal {
        self.available = available;
        self.updatedAt = uint32(block.timestamp);
    }
}

contract Managed {
    error AccessManagedUnauthorized(address caller);

    /// @custom:storage-location erc7201:openzeppelin.storage.AccessManaged
    struct AccessManagedStorage {
        address _authority;
        bool _consumingSchedule;
    }

    // keccak256(abi.encode(uint256(keccak256("openzeppelin.storage.AccessManaged")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant AccessManagedStorageLocation =
        0xf3177357ab46d8af007ab3fdb9af81da189e1068fefdc0073dca88a2cab40a00;

    function _getAccessManagedStorage() private pure returns (AccessManagedStorage storage $) {
        assembly {
            $.slot := AccessManagedStorageLocation
        }
    }

    modifier restricted() {
        _checkCanCall(_msgSender(), _msgData());
        _;
    }

    function _msgSender() internal view virtual returns (address) {
        return msg.sender;
    }

    function _msgData() internal view virtual returns (bytes calldata) {
        return msg.data;
    }

    function authority() public view virtual returns (address) {
        AccessManagedStorage storage $ = _getAccessManagedStorage();
        return $._authority;
    }

    function _checkCanCall(address caller, bytes calldata data) internal virtual {
        AccessManagedStorage storage $ = _getAccessManagedStorage();
        (bool immediate, uint32 delay) = AuthorityUtils.canCallWithDelay(
            authority(),
            caller,
            address(this),
            bytes4(data[0:4])
        );
        if (!immediate) {
            if (delay > 0) {
                $._consumingSchedule = true;
                IAccessManager(authority()).consumeScheduledOp(caller, data);
                $._consumingSchedule = false;
            } else {
                revert AccessManagedUnauthorized(caller);
            }
        }
    }

    struct BucketWrap {
        uint256 tag;
        BucketLib.Bucket bucket;
    }

    /// @custom:storage-location erc7201:example.managed.vault
    struct VaultStorage {
        uint256 quota;
        uint64 cap;
        bool paused;
        mapping(uint32 => uint256) flags;
        mapping(uint32 => BucketWrap) buckets;
        mapping(uint32 => uint256) ledger;
    }

    bytes32 private constant VAULT_LOCATION =
        0x7334964e6b4990a783007346b80b19a75c66964c277a075ee87bef496eb6d400;

    function _vault() private pure returns (VaultStorage storage $) {
        assembly {
            $.slot := VAULT_LOCATION
        }
    }

    event FreezeUpdated(bool paused);
    event QuotaUpdated(uint256 quota);
    event FlagUpdated(uint32 id, uint8 flag, bool allowed);
    event BucketStamped(uint32 id, uint104 available);
    error InvalidBounds(uint16 lo, uint16 hi);
    event BoundsUpdated(uint16 lo, uint16 hi);

    function setFrozen(bool frozen_) external restricted {
        _vault().paused = frozen_;
        emit FreezeUpdated(frozen_);
    }

    function setQuota(uint256 newQuota) external restricted {
        _vault().quota = newQuota;
        emit QuotaUpdated(newQuota);
    }

    function setCap(uint64 newCap) external restricted {
        _vault().cap = newCap;
    }

    function setFlag(uint32 id, uint8 flag, bool allowed) external restricted {
        FlagLib.setBit(_vault().flags, id, flag, allowed);
        emit FlagUpdated(id, flag, allowed);
    }

    function bumpQuota(uint256 delta) external restricted returns (uint256) {
        VaultStorage storage s = _vault();
        uint256 next = s.quota + delta;
        s.quota = next;
        emit QuotaUpdated(next);
        return next;
    }

    function swapQuota(uint256 newQuota) external restricted returns (uint256 prev) {
        VaultStorage storage s = _vault();
        prev = s.quota;
        s.quota = newQuota;
        emit QuotaUpdated(newQuota);
    }

    function stampBucket(uint32 id, uint104 available) external restricted {
        BucketLib.setAvailable(_vault().buckets[id].bucket, available);
        emit BucketStamped(id, available);
    }

    function setBounds(uint16 lo, uint16 hi) external restricted {
        require(lo != 0 && lo <= hi, InvalidBounds(lo, hi));
        require((uint256(10000) + hi) * lo <= uint256(hi) * uint256(hi), InvalidBounds(lo, hi));
        _vault().quota = hi;
        emit BoundsUpdated(lo, hi);
    }

    function adjustLedger(uint32 id, uint256 addAmt, uint256 subAmt) external {
        VaultStorage storage s = _vault();
        unchecked {
            s.ledger[id] += addAmt;
            s.ledger[id] -= subAmt;
        }
    }

    function quota() external view returns (uint256) {
        return _vault().quota;
    }

    function paused() external view returns (bool) {
        return _vault().paused;
    }

    function flagBits(uint32 id) external view returns (uint256) {
        return _vault().flags[id];
    }

    function bucketInfo(uint32 id) external view returns (uint104, uint32) {
        BucketLib.Bucket storage b = _vault().buckets[id].bucket;
        return (b.available, b.updatedAt);
    }

    function ledgerOf(uint32 id) external view returns (uint256) {
        return _vault().ledger[id];
    }

    function balanceVia(address token) external view returns (uint256) {
        return IBalanceOf(token).balanceOf(address(this));
    }

    function syncQuotaFrom(address token) external restricted {
        uint256 bal = IBalanceOf(token).balanceOf(address(this));
        VaultStorage storage s = _vault();
        s.quota = bal;
        emit QuotaUpdated(bal);
    }
}
