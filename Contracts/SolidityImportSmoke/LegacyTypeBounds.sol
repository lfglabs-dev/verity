// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

library LegacyTypeBoundConstants {
    uint256 internal constant MAX_U256 = type(uint256).max;
    uint256 internal constant MAX_ALIAS = MAX_U256;
    uint256 internal constant LIB_BAD_DIV = type(uint256).max / 2;

    function helperMax() internal pure returns (uint256, uint8) {
        return (type(uint256).max, type(uint8).max);
    }

    function helperMin() internal pure returns (uint256, uint8) {
        return (type(uint256).min, type(uint8).min);
    }
}

interface LegacyTypeBoundIface {
    function ping() external view returns (bool);
}

contract LegacyTypeBoundDummy {}

contract LegacyTypeBounds {
    uint256 internal constant C_MAX = type(uint256).max;
    uint256 internal constant C_MAX_M1 = type(uint256).max - 1;
    uint256 internal constant C_U8_WRAP = type(uint8).max + 1;
    uint8 internal constant C_U8_MIN = type(uint8).min;
    uint256 internal constant BAD_DIV = type(uint256).max / 2;
    int8 internal constant BAD_SIGNED = type(int8).max;

    mapping(uint256 => uint256) public entries;

    function boundsCore(uint256 x, uint256 y) external pure
        returns (uint256, uint256, uint8, uint8, uint256, uint8)
    {
        return (type(uint256).min, type(uint256).max, type(uint8).min, type(uint8).max,
            type(uint256).max - x, uint8(y) + type(uint8).max);
    }

    function uintAliasBounds() external pure returns (uint256, uint256) {
        return (type(uint).min, type(uint).max);
    }

    function maxWidths1() external pure returns (uint8, uint16, uint24, uint32, uint40, uint48, uint56, uint64) {
        return (type(uint8).max, type(uint16).max, type(uint24).max, type(uint32).max, type(uint40).max, type(uint48).max, type(uint56).max, type(uint64).max);
    }
    function maxWidths2() external pure returns (uint72, uint80, uint88, uint96, uint104, uint112, uint120, uint128) {
        return (type(uint72).max, type(uint80).max, type(uint88).max, type(uint96).max, type(uint104).max, type(uint112).max, type(uint120).max, type(uint128).max);
    }
    function maxWidths3() external pure returns (uint136, uint144, uint152, uint160, uint168, uint176, uint184, uint192) {
        return (type(uint136).max, type(uint144).max, type(uint152).max, type(uint160).max, type(uint168).max, type(uint176).max, type(uint184).max, type(uint192).max);
    }
    function maxWidths4() external pure returns (uint200, uint208, uint216, uint224, uint232, uint240, uint248, uint256) {
        return (type(uint200).max, type(uint208).max, type(uint216).max, type(uint224).max, type(uint232).max, type(uint240).max, type(uint248).max, type(uint256).max);
    }

    function allMins() external pure returns (uint256) {
        uint256 acc = type(uint8).min | type(uint16).min | type(uint24).min | type(uint32).min;
        acc = acc | type(uint40).min | type(uint48).min | type(uint56).min | type(uint64).min;
        acc = acc | type(uint72).min | type(uint80).min | type(uint88).min | type(uint96).min;
        acc = acc | type(uint104).min | type(uint112).min | type(uint120).min | type(uint128).min;
        acc = acc | type(uint136).min | type(uint144).min | type(uint152).min | type(uint160).min;
        acc = acc | type(uint168).min | type(uint176).min | type(uint184).min | type(uint192).min;
        acc = acc | type(uint200).min | type(uint208).min | type(uint216).min | type(uint224).min;
        return acc | type(uint232).min | type(uint240).min | type(uint248).min
            | type(uint256).min | type(uint).min;
    }

    function wrappingAndBitwise() external pure
        returns (uint8, uint256, uint256, uint8, uint256, uint256, uint256, uint256)
    {
        return (type(uint8).max + 1, uint256(type(uint8).max + 1), uint256(type(uint8).max) + 1,
            type(uint8).min - 1, type(uint256).max + 1, type(uint256).min - 1,
            uint256(~type(uint8).min), uint256(1) << type(uint8).max);
    }

    function constantsAndParens() external pure
        returns (uint256, uint256, uint256, uint256, uint256, uint8)
    {
        return (C_MAX, C_MAX_M1, C_U8_WRAP, LegacyTypeBoundConstants.MAX_ALIAS,
            (type(uint256)).max, ((type(uint8))).min);
    }

    function helpersAndPayable(uint256 x) external view
        returns (uint256, uint8, uint256, address payable)
    {
        (uint256 hMax, uint8 hU8Max) = LegacyTypeBoundConstants.helperMax();
        (uint256 hMin, uint8 hU8Min) = LegacyTypeBoundConstants.helperMin();
        require(hMax == C_MAX && hMin == 0 && C_U8_MIN == hU8Min, "bound");
        return (hMax, hU8Max, entries[type(uint256).max] + x, payable(type(uint160).max));
    }

    modifier withBound(uint8 cap, address payable orig) {
        require(cap == type(uint8).max && type(uint8).min == 0 && orig == tx.origin, "bound");
        _;
    }

    function pubBound(uint8 x) public view withBound(type(uint8).max, payable(tx.origin))
        returns (uint8, address payable)
    {
        require(block.number <= type(uint256).max && block.timestamp <= type(uint256).max &&
            tx.gasprice <= type(uint256).max, "ctx");
        return (x + type(uint8).max, payable(type(uint160).max));
    }

    function modAndPublic() external view returns (uint8, address payable) { return pubBound(1); }

    function badConstDiv() external pure returns (uint256) { return BAD_DIV; }
    function badLibConstDiv() external pure returns (uint256) { return LegacyTypeBoundConstants.LIB_BAD_DIV; }
    function badConstSigned() external pure returns (bool) { return BAD_SIGNED > 0; }
}

contract LegacyTypeBoundsImmutable {
    uint256 internal immutable IMM_MAX = type(uint256).max;
    uint8 internal immutable IMM_MIN = type(uint8).min;

    function readImmutables() external view returns (uint256, uint8) {
        return (IMM_MAX, IMM_MIN);
    }
}

contract LegacyTypeBoundsBadImmutable {
    uint256 internal immutable IMM_BAD = type(uint256).max / 2;

    function readBad() external view returns (uint256) { return IMM_BAD; }
}

contract LegacyTypeBoundsRejected {
    function typeInt8Min() external pure returns (int8) { return type(int8).min; }
    function typeInt8Max() external pure returns (int8) { return type(int8).max; }
    function typeInt256Max() external pure returns (int256) { return type(int256).max; }
    function typeInt8MinCmp() external pure returns (bool) { return type(int8).min < 0; }
    function typeInt8MaxCmp() external pure returns (bool) { return type(int8).max > 0; }
    function typeInt256MaxCmp() external pure returns (bool) { return type(int256).max > 0; }
    function typeInt8Cast() external pure returns (uint256) { return uint256(int256(type(int8).max)); }
    function typeInterfaceIdCmp() external pure returns (bool) { return type(LegacyTypeBoundIface).interfaceId == type(LegacyTypeBoundIface).interfaceId; }
    function typeCreationCode() external pure returns (bytes memory) { return type(LegacyTypeBoundDummy).creationCode; }
    function typeRuntimeCode() external pure returns (bytes memory) { return type(LegacyTypeBoundDummy).runtimeCode; }
    function typeContractName() external pure returns (string memory) { return type(LegacyTypeBoundDummy).name; }
    function typeCreationCodeLen() external pure returns (uint256) { return type(LegacyTypeBoundDummy).creationCode.length; }
    function typeRuntimeCodeLen() external pure returns (uint256) { return type(LegacyTypeBoundDummy).runtimeCode.length; }
    function typeStandalone() external pure returns (uint256) { type(uint256); return 1; }
    function typeParenCallee() external pure returns (uint8) { return (type)(uint8).max; }
    function typeParenArg() external pure returns (uint8) { return type((uint8)).max; }
    function typeDivision() external pure returns (uint256) { return type(uint256).max / 2; }
    function addrBalance(address a) external view returns (uint256) { return address(a).balance; }
    function gasLeft() external view returns (uint256) { return gasleft(); }
    function payableFn() external payable returns (uint256) { return 1; }
    function msgValue() external payable returns (uint256) { return msg.value; }
    function blockCoinbase() external view returns (address) { return block.coinbase; }
    function blockDifficulty() external view returns (uint256) { return block.difficulty; }
    function blockGaslimit() external view returns (uint256) { return block.gaslimit; }
    function blockHash(uint256 n) external view returns (bytes32) { return blockhash(n); }
    modifier mSignedBound() { require(type(int8).max > 0); _; }
    modifier mTakeBool(bool ok) { require(ok); _; }
    function modSignedBound() external mSignedBound {}
    function modArgSignedBound() external mTakeBool(type(int8).max > 0) {}
}
