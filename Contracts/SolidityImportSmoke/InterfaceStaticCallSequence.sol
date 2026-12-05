// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IPriceOracle {
    function price() external view returns (uint256);
}

// Same selector as `IPriceOracle.price`, decoded as one narrow unsigned word (#2914).
interface INarrowPriceOracle {
    function price() external view returns (uint16);
}

// Same selector as `IPriceOracle.price`, decoded as one narrow signed word (#2914).
interface ISignedPriceOracle {
    function price() external view returns (int8);
}

// Same selector as `IPriceOracle.price`, decoded as one short fixed-bytes word (#2914).
interface IFixedBytesPriceOracle {
    function price() external view returns (bytes2);
}

enum PriceBand { Low, Mid, High }

// Same selector as `IPriceOracle.price`, decoded as one `enum` word (#2914).
interface IBandPriceOracle {
    function price() external view returns (PriceBand);
}

// A public `bytes2` state variable whose getter has the selector of `IPriceOracle.price`,
// called through the contract type (#2914).
contract FixedBytesTagStore {
    bytes2 public price;
}

contract InterfaceStaticCallFixture {
    uint256 private saved;
    uint256 private observed;

    function read(address oracle) external view returns (uint256) {
        uint256 value = IPriceOracle(oracle).price();
        return value;
    }

    function record(address oracle, uint256 next) external returns (uint256) {
        saved = next;
        uint256 value = IPriceOracle(oracle).price();
        observed = value;
        return value;
    }

    function ping(address oracle, uint256 reject) external returns (uint256) {
        uint256 value;
        saved = reject;
        value = IPriceOracle(oracle).price();
        IPriceOracle(oracle).price();
        if (reject % 2 != 0) revert();
        return value;
    }

    function probe(address oracle, uint256 next) external returns (uint256) {
        saved = next;
        IPriceOracle(oracle).price();
        return next;
    }

    function sum(address first, address second) external view returns (uint256) {
        return quote(first) + quote(second);
    }

    function quote(address oracle) internal view returns (uint256) {
        uint256 value = IPriceOracle(oracle).price();
        return value;
    }

    function capped(address oracle, uint16 cap) external returns (uint256) {
        uint16 rate = INarrowPriceOracle(oracle).price();
        if (rate > cap) rate = cap;
        observed = rate;
        uint16 bumped = rate + 1;
        return bumped;
    }

    function checkNarrow(address oracle, uint256 next) external returns (uint256) {
        saved = next;
        INarrowPriceOracle(oracle).price();
        return next;
    }

    function signedDelta(address oracle, int8 offset) external returns (uint256) {
        int8 delta = ISignedPriceOracle(oracle).price();
        int8 shifted = delta + offset;
        observed = uint256(int256(shifted));
        return observed;
    }

    function checkSignedNarrow(address oracle, uint256 next) external returns (uint256) {
        saved = next;
        ISignedPriceOracle(oracle).price();
        return next;
    }

    function fixedTag(address oracle) external returns (uint256) {
        bytes2 tag = IFixedBytesPriceOracle(oracle).price();
        observed = uint256(uint16(tag));
        return uint256(bytes32(tag));
    }

    function checkFixedNarrow(address oracle, uint256 next) external returns (uint256) {
        saved = next;
        IFixedBytesPriceOracle(oracle).price();
        return next;
    }

    function band(address oracle) external returns (uint256) {
        PriceBand level = IBandPriceOracle(oracle).price();
        observed = uint256(level);
        return uint256(level) * 2 + 1;
    }

    function checkBandNarrow(address oracle, uint256 next) external returns (uint256) {
        saved = next;
        IBandPriceOracle(oracle).price();
        return next;
    }

    function getterTag(address oracle) external returns (uint256) {
        bytes2 tag = FixedBytesTagStore(oracle).price();
        observed = uint256(uint16(tag));
        return uint256(bytes32(tag)) + 1;
    }

    function stored() external view returns (uint256, uint256) {
        return (saved, observed);
    }
}

struct EnvelopeRecord {
    address target;
    uint256 amount;
    bytes payload;
    uint256 nonce;
}

interface IRiskGate {
    function canProceed(
        uint256 positionId,
        uint256 debtAmount,
        uint256 collateralAmount,
        uint256 unitPrice
    ) external view returns (bool);
}

interface IComplianceGate {
    function isPermitted(
        uint256 positionId,
        uint256 nextLimit,
        address caller
    ) external view returns (bool);
}

interface IApprovalPool {
    function onApproveEnvelope(
        address coordinator,
        address proposer,
        EnvelopeRecord calldata record,
        bytes calldata signature
    ) external view returns (bytes32);

    function hasApproved(bytes32 digest) external view returns (bool);
}

contract InterfaceStaticCallGateFixture {
    bytes32 public constant APPROVAL_MAGIC =
        keccak256("InterfaceStaticCallGateFixture.onApproveEnvelope");

    address public admin;
    address public complianceGate;
    mapping(bytes32 => bool) public recorded;

    function checkRiskGate(
        address gateTarget,
        uint256 positionId,
        uint256 debtAmount,
        uint256 collateralAmount,
        uint256 unitPrice
    ) external view returns (uint256) {
        require(
            IRiskGate(gateTarget).canProceed(
                positionId,
                debtAmount,
                collateralAmount,
                unitPrice
            ),
            "Risk gate rejected"
        );
        return debtAmount + collateralAmount;
    }

    function checkComplianceOrAdmin(
        uint256 positionId,
        uint256 nextLimit,
        address account
    ) external view returns (uint256) {
        require(
            msg.sender == admin ||
                IComplianceGate(complianceGate).isPermitted(
                    positionId,
                    nextLimit,
                    account
                ),
            "Not permitted"
        );
        return nextLimit;
    }

    function approveEnvelope(
        EnvelopeRecord memory record,
        bytes memory signature
    ) external returns (bytes32) {
        require(
            IApprovalPool(record.target).onApproveEnvelope(
                address(this),
                msg.sender,
                record,
                signature
            ) == APPROVAL_MAGIC,
            "Approval failed"
        );
        bytes32 digest = keccak256(abi.encode(record));
        bool ok = IApprovalPool(record.target).hasApproved(digest);
        recorded[digest] = ok;
        return digest;
    }
}
