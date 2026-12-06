// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28 <=0.8.34;

/// Stateful EIP-7702 delegation designator fixture modeled on wighawag/stargate's
/// StargateAccount._isDelegatedEoa + initialize pattern.
contract SelfCode7702Fixture {
    address private immutable self_ = address(this);
    address private owner_;
    uint256 private nonce_;

    error NotDelegatedEoa();
    error AlreadyInitialized();

    event Initialized(address indexed account, address indexed owner, address indexed implementation);

    function isDelegatedEoa() public view returns (bool) {
        if (address(this) == self_) return false;
        bytes memory code = address(this).code;
        return code.length == 23 && code[0] == 0xef && code[1] == 0x01 && code[2] == 0x00;
    }

    function delegateTarget() public view returns (address) {
        bytes memory code = address(this).code;
        if (code.length != 23 || code[0] != 0xef || code[1] != 0x01 || code[2] != 0x00) {
            return address(0);
        }
        uint160 acc = 0;
        for (uint256 i = 3; i < 23; i++) {
            acc = (acc << 8) | uint8(code[i]);
        }
        return address(acc);
    }

    function isEmptyCode() external view returns (bool) {
        bytes memory code = address(this).code;
        return code.length == 0;
    }

    function consistentEmptiness() external view returns (bool) {
        bytes memory code = address(this).code;
        return (code.length == 0) == (address(this).code.length == 0);
    }

    function isNonEip3541Bytecode() external view returns (bool) {
        bytes memory code = address(this).code;
        return code.length > 0 && code[0] != 0xef;
    }

    function initialize(address newOwner) external {
        if (!isDelegatedEoa()) revert NotDelegatedEoa();
        if (owner_ != address(0)) revert AlreadyInitialized();
        owner_ = newOwner;
        nonce_ += 1;
        address impl = delegateTarget();
        emit Initialized(address(this), newOwner, impl);
    }

    function state() external view returns (address, uint256) {
        return (owner_, nonce_);
    }
}
