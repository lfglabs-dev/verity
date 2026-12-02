// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

interface IERC20OneSlot {
    function totalSupply() external view returns (uint256);
}

interface ITokenTarget {
    enum ScheduleMode {
        Disabled,
        Linear,
        Cliff
    }

    struct StepLeg {
        address recipient;
        uint96 share;
    }

    struct NestedMeta {
        ScheduleMode mode;
        bytes extra;
    }

    struct ComplexSchedule {
        NestedMeta meta;
        uint256[] milestones;
        StepLeg[] legs;
        string label;
    }

    struct TokenConfig {
        IERC20OneSlot asset;
        string name;
        string symbol;
    }

    struct StaticEnumMeta {
        ScheduleMode mode;
        uint256 cap;
    }

    function initialize(address authority_, TokenConfig calldata initConfig_) external;
    function configureSchedule(address operator_, ComplexSchedule calldata schedule_, bytes calldata hook_) external;
    function configureStaticEnum(StaticEnumMeta calldata meta_, string calldata tag_) external;
}

library OneSlotCreate2Helper {
    error FailedDeployment();

    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
        if (addr == address(0)) {
            revert FailedDeployment();
        }
    }

    function computeAddress(bytes32 salt, bytes32 bytecodeHash) internal view returns (address addr) {
        address deployer = address(this);
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(add(ptr, 0x40), bytecodeHash)
            mstore(add(ptr, 0x20), salt)
            mstore(ptr, deployer)
            let start := add(ptr, 0x0b)
            mstore8(start, 0xff)
            addr := and(keccak256(start, 0x55), 0xffffffffffffffffffffffffffffffffffffffff)
        }
    }
}

contract StatelessProxyStub {
    constructor(address implementation, bytes memory data) payable {
        if (data.length > 0) {
            (bool ok, ) = implementation.delegatecall(data);
            require(ok);
        }
    }
}

contract ProxyFactoryOneSlot {
    mapping(address => bool) private _deployed;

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
