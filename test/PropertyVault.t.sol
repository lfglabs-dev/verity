// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyVaultTest
 * @notice Property-based tests extracted from formally verified Lean theorems
 * @dev Maps all 14 executable theorems from Contracts/Vault/Proofs/{Correctness,Conservation}.lean
 *      to Foundry fuzz tests against compiled Yul/EVM bytecode.
 */
contract PropertyVaultTest is YulTestBase {
    address vault;

    uint256 constant TOTAL_ASSETS_SLOT = 0;
    uint256 constant TOTAL_SUPPLY_SLOT = 1;
    uint256 constant SHARE_BALANCES_SLOT = 2;

    function setUp() public {
        vault = deployYul("Vault");
        require(vault != address(0), "Deploy failed");
    }

    // -------------------------------------------------------------------------
    // Correctness.lean (6 theorems) - Read-Only View Properties
    // -------------------------------------------------------------------------

    /// Property 1: totalAssets_meets_spec
    function testProperty_TotalAssets_MeetsSpec(uint256 assets) public {
        writeVaultStorage(TOTAL_ASSETS_SLOT, assets);
        assertEq(callTotalAssets(), assets, "totalAssets doesn't meet spec");
    }

    /// Property 2: totalAssets_preserves_state
    function testProperty_TotalAssets_PreservesState(
        address user, uint256 assets, uint256 supply, uint256 shares
    ) public {
        writeVaultStorage(TOTAL_ASSETS_SLOT, assets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, supply);
        setShares(user, shares);
        callTotalAssets();
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), assets, "totalAssets modified slot 0");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), supply, "totalAssets modified slot 1");
        assertEq(getShares(user), shares, "totalAssets modified share balance");
    }

    /// Property 3: totalSupply_meets_spec
    function testProperty_TotalSupply_MeetsSpec(uint256 supply) public {
        writeVaultStorage(TOTAL_SUPPLY_SLOT, supply);
        assertEq(callTotalSupply(), supply, "totalSupply doesn't meet spec");
    }

    /// Property 4: totalSupply_preserves_state
    function testProperty_TotalSupply_PreservesState(
        address user, uint256 assets, uint256 supply, uint256 shares
    ) public {
        writeVaultStorage(TOTAL_ASSETS_SLOT, assets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, supply);
        setShares(user, shares);
        callTotalSupply();
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), assets, "totalSupply modified slot 0");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), supply, "totalSupply modified slot 1");
        assertEq(getShares(user), shares, "totalSupply modified share balance");
    }

    /// Property 5: balanceOf_meets_spec
    function testProperty_BalanceOf_MeetsSpec(address addr, uint256 shares) public {
        setShares(addr, shares);
        assertEq(callBalanceOf(addr), shares, "balanceOf doesn't meet spec");
    }

    /// Property 6: balanceOf_preserves_state
    function testProperty_BalanceOf_PreservesState(
        address addr, uint256 assets, uint256 supply, uint256 shares
    ) public {
        writeVaultStorage(TOTAL_ASSETS_SLOT, assets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, supply);
        setShares(addr, shares);
        callBalanceOf(addr);
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), assets, "balanceOf modified slot 0");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), supply, "balanceOf modified slot 1");
        assertEq(getShares(addr), shares, "balanceOf modified share balance");
    }

    // -------------------------------------------------------------------------
    // Conservation.lean (8 theorems) - Spec, Reverts, Conservation & Invariants
    // -------------------------------------------------------------------------

    /// Property 7: deposit_meets_spec
    function testProperty_Deposit_MeetsSpec(
        address sender, address other, uint256 initShares, uint256 initAssets,
        uint256 initSupply, uint256 otherShares, uint256 assets
    ) public {
        vm.assume(sender != other);
        vm.assume(assets <= type(uint256).max - initShares);
        vm.assume(assets <= type(uint256).max - initAssets);
        vm.assume(assets <= type(uint256).max - initSupply);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initAssets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSupply);
        writeVaultStorage(3, 0xCAFE);
        setShares(sender, initShares);
        setShares(other, otherShares);

        vm.record();
        vm.prank(sender);
        (bool success,) = vault.call(abi.encodeWithSignature("deposit(uint256)", assets));
        require(success, "deposit failed");
        assertOnlyVaultAssetSlotsWritten(sender);

        assertEq(getShares(sender), initShares + assets, "sender shares mismatch");
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), initAssets + assets, "totalAssets mismatch");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), initSupply + assets, "totalSupply mismatch");
        assertEq(getShares(other), otherShares, "deposit modified other user's shares");
        assertEq(readVaultStorage(3), 0xCAFE, "deposit modified unrelated storage slot");
    }

    /// Property 8: withdraw_meets_spec
    function testProperty_Withdraw_MeetsSpec(
        address sender, address other, uint256 initShares, uint256 initAssets,
        uint256 initSupply, uint256 otherShares, uint256 shares
    ) public {
        vm.assume(sender != other);
        vm.assume(shares <= initShares && shares <= initAssets && shares <= initSupply);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initAssets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSupply);
        writeVaultStorage(3, 0xBEEF);
        setShares(sender, initShares);
        setShares(other, otherShares);

        vm.record();
        vm.prank(sender);
        (bool success,) = vault.call(abi.encodeWithSignature("withdraw(uint256)", shares));
        require(success, "withdraw failed");
        assertOnlyVaultAssetSlotsWritten(sender);

        assertEq(getShares(sender), initShares - shares, "sender shares mismatch");
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), initAssets - shares, "totalAssets mismatch");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), initSupply - shares, "totalSupply mismatch");
        assertEq(getShares(other), otherShares, "withdraw modified other user's shares");
        assertEq(readVaultStorage(3), 0xBEEF, "withdraw modified unrelated storage slot");
    }

    /// Property 9: withdraw_reverts_when_insufficient_shares
    function testProperty_Withdraw_RevertsWhenInsufficientShares(
        address sender, uint256 initShares, uint256 initAssets, uint256 initSupply, uint256 shares
    ) public {
        vm.assume(shares > initShares);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initAssets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSupply);
        setShares(sender, initShares);

        vm.prank(sender);
        (bool success, bytes memory data) = vault.call(abi.encodeWithSignature("withdraw(uint256)", shares));
        assertFalse(success, "withdraw should revert on insufficient shares");
        assertEq(
            data,
            abi.encodeWithSignature("Error(string)", "Insufficient shares"),
            "wrong revert reason on insufficient shares"
        );

        assertEq(getShares(sender), initShares, "reverted withdraw modified shares");
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), initAssets, "reverted withdraw modified totalAssets");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), initSupply, "reverted withdraw modified totalSupply");
    }

    /// Property 10: deposit_share_asset_conservation
    function testProperty_Deposit_ShareAssetConservation(
        address sender, uint256 initShares, uint256 initAssets, uint256 initSupply, uint256 assets
    ) public {
        vm.assume(assets <= type(uint256).max - initShares);
        vm.assume(assets <= type(uint256).max - initAssets);
        vm.assume(assets <= type(uint256).max - initSupply);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initAssets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSupply);
        setShares(sender, initShares);

        vm.record();
        vm.prank(sender);
        (bool success,) = vault.call(abi.encodeWithSignature("deposit(uint256)", assets));
        require(success, "deposit failed");
        assertOnlyVaultAssetSlotsWritten(sender);

        uint256 dAssets = readVaultStorage(TOTAL_ASSETS_SLOT) - initAssets;
        uint256 dSupply = readVaultStorage(TOTAL_SUPPLY_SLOT) - initSupply;
        uint256 dShares = getShares(sender) - initShares;
        assertEq(dAssets, dSupply, "asset/supply delta mismatch on deposit");
        assertEq(dShares, assets, "share delta mismatch on deposit");
        assertEq(dAssets, assets, "asset delta mismatch on deposit");
    }

    /// Property 11: withdraw_share_asset_conservation
    function testProperty_Withdraw_ShareAssetConservation(
        address sender, uint256 initShares, uint256 initAssets, uint256 initSupply, uint256 shares
    ) public {
        vm.assume(shares <= initShares && shares <= initAssets && shares <= initSupply);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initAssets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSupply);
        setShares(sender, initShares);

        vm.record();
        vm.prank(sender);
        (bool success,) = vault.call(abi.encodeWithSignature("withdraw(uint256)", shares));
        require(success, "withdraw failed");
        assertOnlyVaultAssetSlotsWritten(sender);

        uint256 dAssets = initAssets - readVaultStorage(TOTAL_ASSETS_SLOT);
        uint256 dSupply = initSupply - readVaultStorage(TOTAL_SUPPLY_SLOT);
        uint256 dShares = initShares - getShares(sender);
        assertEq(dAssets, dSupply, "asset/supply delta mismatch on withdraw");
        assertEq(dShares, shares, "share delta mismatch on withdraw");
        assertEq(dAssets, shares, "asset delta mismatch on withdraw");
    }

    /// Property 12: deposit_withdraw_roundtrip
    function testProperty_DepositWithdraw_Roundtrip(
        address sender, uint256 initShares, uint256 initAssets, uint256 initSupply, uint256 assets
    ) public {
        vm.assume(assets <= type(uint256).max - initShares);
        vm.assume(assets <= type(uint256).max - initAssets);
        vm.assume(assets <= type(uint256).max - initSupply);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initAssets);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSupply);
        setShares(sender, initShares);

        vm.prank(sender);
        (bool ok1,) = vault.call(abi.encodeWithSignature("deposit(uint256)", assets));
        require(ok1, "deposit failed");

        vm.prank(sender);
        (bool ok2,) = vault.call(abi.encodeWithSignature("withdraw(uint256)", assets));
        require(ok2, "withdraw failed");

        assertEq(getShares(sender), initShares, "roundtrip share balance mismatch");
        assertEq(readVaultStorage(TOTAL_ASSETS_SLOT), initAssets, "roundtrip totalAssets mismatch");
        assertEq(readVaultStorage(TOTAL_SUPPLY_SLOT), initSupply, "roundtrip totalSupply mismatch");
    }

    /// Property 13: deposit_preserves_assets_supply_synced
    function testProperty_Deposit_PreservesAssetsSupplySynced(
        address sender, uint256 initShares, uint256 initSynced, uint256 assets
    ) public {
        vm.assume(assets <= type(uint256).max - initShares);
        vm.assume(assets <= type(uint256).max - initSynced);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initSynced);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSynced);
        setShares(sender, initShares);

        vm.record();
        vm.prank(sender);
        (bool success,) = vault.call(abi.encodeWithSignature("deposit(uint256)", assets));
        require(success, "deposit failed");
        assertOnlyVaultAssetSlotsWritten(sender);

        assertEq(
            readVaultStorage(TOTAL_ASSETS_SLOT),
            readVaultStorage(TOTAL_SUPPLY_SLOT),
            "deposit broke totalAssets == totalSupply invariant"
        );
    }

    /// Property 14: withdraw_preserves_assets_supply_synced
    function testProperty_Withdraw_PreservesAssetsSupplySynced(
        address sender, uint256 initShares, uint256 initSynced, uint256 shares
    ) public {
        vm.assume(shares <= initShares && shares <= initSynced);

        writeVaultStorage(TOTAL_ASSETS_SLOT, initSynced);
        writeVaultStorage(TOTAL_SUPPLY_SLOT, initSynced);
        setShares(sender, initShares);

        vm.record();
        vm.prank(sender);
        (bool success,) = vault.call(abi.encodeWithSignature("withdraw(uint256)", shares));
        require(success, "withdraw failed");
        assertOnlyVaultAssetSlotsWritten(sender);

        assertEq(
            readVaultStorage(TOTAL_ASSETS_SLOT),
            readVaultStorage(TOTAL_SUPPLY_SLOT),
            "withdraw broke totalAssets == totalSupply invariant"
        );
    }

    // -------------------------------------------------------------------------
    // Utility Functions
    // -------------------------------------------------------------------------

    function readVaultStorage(uint256 slot) internal view returns (uint256) {
        return readStorage(vault, slot);
    }

    function writeVaultStorage(uint256 slot, uint256 value) internal {
        vm.store(vault, bytes32(slot), bytes32(value));
    }

    function getShares(address addr) internal view returns (uint256) {
        return uint256(vm.load(vault, keccak256(abi.encode(addr, SHARE_BALANCES_SLOT))));
    }

    function setShares(address addr, uint256 amount) internal {
        vm.store(vault, keccak256(abi.encode(addr, SHARE_BALANCES_SLOT)), bytes32(amount));
    }

    function assertOnlyVaultAssetSlotsWritten(address sender) internal {
        (, bytes32[] memory writes) = vm.accesses(vault);
        bytes32 senderSlot = keccak256(abi.encode(sender, SHARE_BALANCES_SLOT));
        for (uint256 i = 0; i < writes.length; i++) {
            bytes32 slot = writes[i];
            assertTrue(
                slot == bytes32(TOTAL_ASSETS_SLOT) ||
                    slot == bytes32(TOTAL_SUPPLY_SLOT) ||
                    slot == senderSlot,
                "wrote unexpected storage slot"
            );
        }
    }

    function callTotalAssets() internal view returns (uint256) {
        (bool success, bytes memory data) = vault.staticcall(abi.encodeWithSignature("totalAssets()"));
        require(success, "totalAssets staticcall failed");
        return abi.decode(data, (uint256));
    }

    function callTotalSupply() internal view returns (uint256) {
        (bool success, bytes memory data) = vault.staticcall(abi.encodeWithSignature("totalSupply()"));
        require(success, "totalSupply staticcall failed");
        return abi.decode(data, (uint256));
    }

    function callBalanceOf(address addr) internal view returns (uint256) {
        (bool success, bytes memory data) = vault.staticcall(abi.encodeWithSignature("balanceOf(address)", addr));
        require(success, "balanceOf staticcall failed");
        return abi.decode(data, (uint256));
    }
}
