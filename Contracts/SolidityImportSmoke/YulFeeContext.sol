// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// @notice Generic fixture for inline-assembly `basefee()` and `gasprice()` reads.
contract FeeContext {
    function _helperFees() internal view returns (uint256 base, uint256 price) {
        assembly ("memory-safe") {
            base := basefee()
            price := gasprice()
        }
    }

    function readFees()
        external
        view
        returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256)
    {
        uint256 base;
        uint256 price;
        uint256 combined;
        assembly ("memory-safe") {
            base := basefee()
            price := gasprice()
            combined := add(mul(basefee(), 3), gasprice())
        }
        (uint256 helperBase, uint256 helperPrice) = _helperFees();
        return (base, price, combined, helperBase, helperPrice, block.basefee, tx.gasprice);
    }
}
