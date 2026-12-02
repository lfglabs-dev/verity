// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

import {
    ITokenTarget,
    OneSlotCreate2Helper,
    StatelessProxyStub
} from "./ProxyFactoryOneSlot.sol";

contract ProxyFactoryTwoSlots {
    mapping(address => bool) private _deployed;
    uint256 private _unrelatedExtraSlot;

    function predictProxy(address impl_, ITokenTarget.TokenConfig calldata config_, bytes32 salt_)
        external
        view
        returns (address)
    {
        return OneSlotCreate2Helper.computeAddress(salt_, keccak256(_creationCode(impl_, config_)));
    }

    function createProxy(address impl_, ITokenTarget.TokenConfig calldata config_, bytes32 salt_)
        external
        returns (address proxy)
    {
        proxy = OneSlotCreate2Helper.deploy(0, salt_, _creationCode(impl_, config_));
        _deployed[proxy] = true;
    }

    function deployOnly(address impl_, ITokenTarget.TokenConfig calldata config_, bytes32 salt_)
        external
        returns (address)
    {
        return OneSlotCreate2Helper.deploy(0, salt_, _creationCode(impl_, config_));
    }

    function encodeMemoryConfig(address auth_, ITokenTarget.TokenConfig memory cfg_)
        external
        pure
        returns (bytes32)
    {
        return keccak256(abi.encodeCall(ITokenTarget.initialize, (auth_, cfg_)));
    }

    function encodeComplexCall(
        address operator_,
        ITokenTarget.ComplexSchedule calldata schedule_,
        bytes calldata hook_
    ) external pure returns (bytes32) {
        return keccak256(abi.encodeCall(ITokenTarget.configureSchedule, (operator_, schedule_, hook_)));
    }

    function encodeStaticEnumBesideString(
        ITokenTarget.ScheduleMode mode_,
        uint256 cap_,
        string calldata tag_
    ) external pure returns (bytes32) {
        ITokenTarget.StaticEnumMeta memory meta = ITokenTarget.StaticEnumMeta({mode: mode_, cap: cap_});
        return keccak256(abi.encodeCall(ITokenTarget.configureStaticEnum, (meta, tag_)));
    }

    function _creationCode(address impl_, ITokenTarget.TokenConfig calldata config)
        internal
        pure
        returns (bytes memory)
    {
        bytes memory initData = abi.encodeCall(ITokenTarget.initialize, (address(0xBEEF), config));
        return bytes.concat(type(StatelessProxyStub).creationCode, abi.encode(impl_, initData));
    }
}
