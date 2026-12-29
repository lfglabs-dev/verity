// SPDX-License-Identifier: MIT
pragma solidity >=0.8.24;

// Contract- and interface-typed `constant`s (#3265). The three oracle addresses are the
// first CREATE addresses of the differential sender after the fixture itself (nonces 1-3),
// where `check_contract_constant.py` deploys `WordStaticOracle` mocks; 0x77 has no code.

interface IWordOracle {
    function allowed(address account) external view returns (bool);
    function quote(uint256 amount, bytes32 tag) external view returns (uint256);
}

interface IWordOracleExt is IWordOracle {}

// File-level: a contract constant through an address constant.
address constant FOLDING_ADDRESS = 0x9fE46736679d2D9a65F0992F2272dE9f3c7fa6e0;
IWordOracle constant FOLDING = IWordOracle(FOLDING_ADDRESS);

library ContractConstantTargets {
    IWordOracle internal constant REVERTING =
        IWordOracle(payable(0xCf7Ed3AccA5a467e9e704C703E8D87F634fB0Fc9));
}

abstract contract ContractConstantBase {
    IWordOracle internal constant NO_CODE = IWordOracle(address(uint160(0x77)));
}

contract ContractConstantFixture is ContractConstantBase {
    error Denied(address account);

    IWordOracle private constant ALLOWING = IWordOracle(0xe7f1725E7734CE288F8367e1Bb143E90bb3F0512);
    IWordOracleExt private constant ALLOWING_EXT = IWordOracleExt(address(ALLOWING));
    IWordOracle private constant ALLOWING_ALIAS = ALLOWING_EXT;
    IWordOracle private constant HASHED = IWordOracle(address(uint160(uint256(keccak256("oracle")))));
    IWordOracle public constant PUBLISHED = FOLDING;

    uint256 private saved;

    function allowedDirect(address account) external view returns (bool) {
        return ALLOWING.allowed(account);
    }

    function allowedLiteral(address account) external view returns (bool) {
        return IWordOracle(0xe7f1725E7734CE288F8367e1Bb143E90bb3F0512).allowed(account);
    }

    function allowedAlias(address account) external view returns (bool) {
        return ALLOWING_ALIAS.allowed(account);
    }

    function gate(uint256 next) external returns (uint256) {
        if (!ALLOWING.allowed(msg.sender)) revert Denied(msg.sender);
        saved = next;
        return next;
    }

    function quoteFolding(uint256 amount, bytes32 tag) external returns (uint256) {
        uint256 value = FOLDING.quote(amount, tag);
        saved = value;
        return value;
    }

    function quoteReverting(uint256 amount) external returns (uint256) {
        saved = amount;
        return ContractConstantTargets.REVERTING.quote(amount, bytes32(0));
    }

    function quoteNoCode(uint256 amount) external returns (uint256) {
        saved = amount;
        return NO_CODE.quote(amount, bytes32(0));
    }

    function viaHelper(uint256 amount, bytes32 tag) external view returns (uint256) {
        return ask(FOLDING, amount, tag);
    }

    function ask(IWordOracle oracle, uint256 amount, bytes32 tag) internal view returns (uint256) {
        return oracle.quote(amount, tag);
    }

    function pick(bool folding) external pure returns (IWordOracle) {
        return folding ? FOLDING : ALLOWING;
    }

    function addresses() external pure returns (address, address, address, address) {
        return (address(ALLOWING_ALIAS), address(ContractConstantTargets.REVERTING), address(NO_CODE),
            address(HASHED));
    }

    function isKnown(IWordOracle oracle) external pure returns (bool) {
        return oracle == ALLOWING || oracle == FOLDING;
    }

    function noCodeLength() external view returns (uint256) {
        return address(NO_CODE).code.length;
    }

    function stored() external view returns (uint256) {
        return saved;
    }
}
