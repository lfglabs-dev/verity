// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28 <=0.8.34;

/// Exact reproduction from issue #3107 (wighawag/stargate StargateAccount._isDelegatedEoa).
contract DelegatedCheck {
    address private immutable self_ = address(this);

    /// True when this code runs for an EOA through an EIP-7702 delegation designator (0xef0100 || address).
    function isDelegatedEoa() external view returns (bool) {
        if (address(this) == self_) return false;
        bytes memory code = address(this).code;
        return code.length == 23 && code[0] == 0xef && code[1] == 0x01 && code[2] == 0x00;
    }
}

/// Extended checks for `address(this).code`: delegate extraction, parenthesized/payable forms,
/// EIP-3541 non-0xef check, and consistency with `address(this).code.length == 0`.
contract SelfCode7702Extended {
    address private immutable self_ = address(this);

    function isDelegatedEoa() external view returns (bool) {
        if (address(this) == self_) return false;
        bytes memory code = address(this).code;
        return code.length == 23 && code[0] == 0xef && code[1] == 0x01 && code[2] == 0x00;
    }

    function isDelegatedEoaParenPayable() external view returns (bool) {
        if (address(this) == self_) return false;
        bytes memory code = payable(address(this)).code;
        bytes memory codeParen = (address(this)).code;
        return code.length == 23 && codeParen.length == 23
            && code[0] == 0xef && code[1] == 0x01 && code[2] == 0x00;
    }

    function delegateTarget() external view returns (address) {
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

    function consistentEmptiness() external view returns (bool) {
        bytes memory code = address(this).code;
        return (code.length == 0) == (address(this).code.length == 0);
    }

    function isNotEip3541() external view returns (bool) {
        bytes memory code = address(this).code;
        return code.length > 0 && code[0] != 0xef;
    }
}

contract SelfCode7702AliasRejection {
    function aliased() external view returns (bool) {
        address self = address(this);
        bytes memory code = self.code;
        return code.length == 23;
    }
}
