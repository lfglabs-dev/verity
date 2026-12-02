// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

interface IERC20Like {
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
        IERC20Like asset;
        string name;
        string symbol;
    }

    function initialize(address authority_, TokenConfig calldata initConfig_) external;
    function configureSchedule(address operator_, ComplexSchedule calldata schedule_, bytes calldata hook_) external;
}

library ProxyErrors {
    error InsufficientBalance(uint256 balance, uint256 needed);
    error FailedDeployment();
    error ZeroAuthority();
    error ProxyUninitialized();
}

library LowLevelCallHelper {
    function returnDataSize() internal pure returns (uint256 size) {
        assembly ("memory-safe") {
            size := returndatasize()
        }
    }

    function bubbleRevert() internal pure {
        assembly ("memory-safe") {
            let fmp := mload(0x40)
            returndatacopy(fmp, 0x00, returndatasize())
            revert(fmp, returndatasize())
        }
    }
}

library Create2Helper {
    error Create2EmptyBytecode();

    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        if (address(this).balance < amount) {
            revert ProxyErrors.InsufficientBalance(address(this).balance, amount);
        }
        if (bytecode.length == 0) {
            revert Create2EmptyBytecode();
        }
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
        if (addr == address(0)) {
            if (LowLevelCallHelper.returnDataSize() == 0) {
                revert ProxyErrors.FailedDeployment();
            } else {
                LowLevelCallHelper.bubbleRevert();
            }
        }
    }

    function computeAddress(bytes32 salt, bytes32 bytecodeHash) internal view returns (address) {
        return computeAddress(salt, bytecodeHash, address(this));
    }

    function computeAddress(bytes32 salt, bytes32 bytecodeHash, address deployer) internal pure returns (address addr) {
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

contract MockProxy {
    bytes32 internal constant IMPLEMENTATION_SLOT =
        0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;

    constructor() payable {
        assembly ("memory-safe") {
            let cs := codesize()
            codecopy(0x80, 0, cs)
            let base := 0
            for { let p := 0 } lt(p, cs) { p := add(p, 1) } {
                if iszero(base) {
                    if eq(mload(add(0x80, add(p, 0x20))), 0x40) {
                        let dlen := mload(add(0x80, add(p, 0x40)))
                        if eq(add(add(p, 0x60), and(add(dlen, 31), not(31))), cs) {
                            base := add(0x80, p)
                        }
                    }
                }
            }
            let dlen := mload(add(base, 0x40))
            if iszero(dlen) {
                mstore(0x00, shl(224, 0x5c427cd9))
                revert(0x00, 0x04)
            }
            let impl := mload(base)
            sstore(IMPLEMENTATION_SLOT, impl)
            let ok := delegatecall(gas(), impl, add(base, 0x60), dlen, 0x00, 0x00)
            if iszero(ok) {
                returndatacopy(0x00, 0x00, returndatasize())
                revert(0x00, returndatasize())
            }
        }
    }
}

contract MockImplementation is ITokenTarget {
    uint256 private _initializedTag;

    function initialize(address authority_, TokenConfig calldata initConfig_) external override {
        if (authority_ == address(0)) {
            revert ProxyErrors.ZeroAuthority();
        }
        if (bytes(initConfig_.symbol).length == 0) {
            revert("empty-symbol");
        }
        if (address(initConfig_.asset) == address(0xdead)) {
            assembly ("memory-safe") {
                revert(0, 0)
            }
        }
        _initializedTag =
            uint256(uint160(authority_)) ^
            uint256(keccak256(bytes(initConfig_.name))) ^
            uint256(keccak256(bytes(initConfig_.symbol)));
    }

    function configureSchedule(address, ComplexSchedule calldata, bytes calldata) external override {}
}

contract ProxyFactorySequence {
    struct ProxyFactoryStorage {
        address authorityAddr;
        mapping(address account => bool) isDeployed;
        uint256 deployedCount;
    }

    // keccak256(abi.encode(uint256(keccak256("verity.smoke.ProxyFactoryStorage")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant PROXY_FACTORY_STORAGE_LOCATION =
        0x41925bd04e0583bf67c225a67cd0eb947be5fa3ef2419eb0a54e887ab9a75300;

    function _getProxyFactoryStorage() private pure returns (ProxyFactoryStorage storage $) {
        assembly {
            $.slot := PROXY_FACTORY_STORAGE_LOCATION
        }
    }

    event ProxyCreated(address indexed proxy, address indexed asset, bytes32 indexed salt);

    address public immutable IMPLEMENTATION;

    constructor(address implementation_) {
        IMPLEMENTATION = implementation_;
    }

    function setAuthority(address authority_) external {
        _getProxyFactoryStorage().authorityAddr = authority_;
    }

    function authority() public view returns (address) {
        return _getProxyFactoryStorage().authorityAddr;
    }

    function createProxy(ITokenTarget.TokenConfig calldata config_, bytes32 salt_)
        external
        returns (address proxy)
    {
        proxy = Create2Helper.deploy({amount: 0, salt: salt_, bytecode: _creationCode(config_)});
        ProxyFactoryStorage storage $ = _getProxyFactoryStorage();
        $.isDeployed[proxy] = true;
        $.deployedCount += 1;
        emit ProxyCreated({proxy: proxy, asset: address(config_.asset), salt: salt_});
    }

    function predictProxy(ITokenTarget.TokenConfig calldata config_, bytes32 salt_)
        external
        view
        returns (address)
    {
        return Create2Helper.computeAddress({salt: salt_, bytecodeHash: keccak256(_creationCode(config_))});
    }

    function isDeployed(address account_) external view returns (bool) {
        return _getProxyFactoryStorage().isDeployed[account_];
    }

    function deployedCount() external view returns (uint256) {
        return _getProxyFactoryStorage().deployedCount;
    }

    function encodeInitCallMemory(
        address auth_,
        ITokenTarget.TokenConfig memory cfg_
    ) external pure returns (bytes32 callHash) {
        callHash = keccak256(abi.encodeCall(ITokenTarget.initialize, (auth_, cfg_)));
    }

    function predictBetweenEncodes(
        address auth_,
        ITokenTarget.TokenConfig calldata config_,
        bytes32 salt_,
        uint256 marker_
    ) external view returns (bytes32 firstHash, bytes32 afterWord, address predicted) {
        bytes memory first = abi.encodeCall(ITokenTarget.initialize, (auth_, config_));
        predicted = Create2Helper.computeAddress(salt_, keccak256(first));
        bytes memory afterBuf = abi.encode(marker_, predicted);
        firstHash = keccak256(first);
        afterWord = keccak256(afterBuf);
    }

    function encodeComplexCall(
        uint8 variant_,
        address operator_,
        ITokenTarget.ComplexSchedule calldata schedule_,
        bytes calldata hook_
    ) external pure returns (bytes32 digest) {
        if (variant_ == 0) {
            digest = keccak256(abi.encodeCall(ITokenTarget.configureSchedule, (operator_, schedule_, hook_)));
        } else if (variant_ == 1) {
            digest = keccak256(
                abi.encodeWithSelector(ITokenTarget.configureSchedule.selector, operator_, schedule_, hook_)
            );
        } else {
            digest = keccak256(
                abi.encodeWithSignature(
                    "configureSchedule(address,((uint8,bytes),uint256[],(address,uint96)[],string),bytes)",
                    operator_,
                    schedule_,
                    hook_
                )
            );
        }
    }

    function _creationCode(ITokenTarget.TokenConfig calldata config) internal view returns (bytes memory) {
        bytes memory initData = abi.encodeCall(ITokenTarget.initialize, (authority(), config));
        return bytes.concat(type(MockProxy).creationCode, abi.encode(IMPLEMENTATION, initData));
    }
}
