// SPDX-License-Identifier: MIT
pragma solidity >=0.8.24;

// Smoke and rejection fixtures for contract- and interface-typed `constant`s (#3265).

interface IWordTarget {
    function flag(address account) external view returns (bool);
    function signal(uint256 code) external;
}

contract ContractConstantCall {
    IWordTarget private constant TARGET = IWordTarget(0x1234567890123456789012345678901234567890);

    function viaConstant(address account) external view returns (bool) {
        return TARGET.flag(account);
    }

    function viaLiteral(address account) external view returns (bool) {
        return IWordTarget(0x1234567890123456789012345678901234567890).flag(account);
    }

    function signalViaConstant(uint256 code) external {
        TARGET.signal(code);
    }

    function signalViaLiteral(uint256 code) external {
        IWordTarget(0x1234567890123456789012345678901234567890).signal(code);
    }

    function target() external pure returns (address) {
        return address(TARGET);
    }
}

// An enum-typed constant stays outside this slice.
contract EnumConstantRejection {
    enum Mode { Low, High }

    Mode private constant MODE = Mode.High;

    function mode() external pure returns (Mode) {
        return MODE;
    }
}
