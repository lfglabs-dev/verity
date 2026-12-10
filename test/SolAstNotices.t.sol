// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Notices.sol";

/// The logs and revert bytes solc produces for `Notices.sol`, against which the direct
/// checker's log view (`modelLog?`) and exit encodings (`Error(string)`, `Panic`) are compared.
/// Run under via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstNoticesTest is Test {
    Notices n;

    function setUp() public { n = new Notices(); }

    function test_move_log() public {
        address to = address(0xBEEF);
        vm.recordLogs();
        n.move(to, 7);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs.length, 1);
        assertEq(logs[0].topics.length, 3);
        assertEq(logs[0].topics[0], keccak256("Moved(address,address,uint256)"));
        assertEq(logs[0].topics[0], bytes32(uint256(25495841508495438250197387673225894058854127757101326396379670462747434945)));
        assertEq(logs[0].topics[1], bytes32(uint256(uint160(address(this)))));
        assertEq(logs[0].topics[2], bytes32(uint256(uint160(to))));
        assertEq(logs[0].data, abi.encode(uint256(7)));
    }

    function test_flag_log() public {
        vm.recordLogs();
        n.flag(9);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs[0].topics.length, 1);
        assertEq(logs[0].topics[0], keccak256("Flagged(bool,uint64)"));
        assertEq(logs[0].data, abi.encode(uint256(1), uint256(9)));
    }

    function test_tag_log() public {
        vm.recordLogs();
        n.tag(200, 5);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs[0].topics.length, 2);
        assertEq(logs[0].topics[0], keccak256("Tagged(uint8,uint256)"));
        assertEq(logs[0].topics[1], bytes32(uint256(200)));
        assertEq(logs[0].data, abi.encode(uint256(5)));
    }

    function test_add_log_and_rollback() public {
        vm.recordLogs();
        n.add(3);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs.length, 1);
        assertEq(logs[0].topics[2], bytes32(uint256(uint160(address(n)))));
        assertEq(n.total(), 3);
        // overflow: Panic(0x11), no log kept
        vm.recordLogs();
        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", uint256(0x11)));
        n.add(type(uint256).max);
        assertEq(vm.getRecordedLogs().length, 0);
        assertEq(n.total(), 3);
    }

    function test_exits() public {
        vm.expectRevert(bytes(""));
        n.nothing();
        vm.expectRevert(abi.encodeWithSignature("Error(string)", "too small"));
        n.needs(1);
        n.needs(2);
        vm.expectRevert(abi.encodeWithSignature("Error(string)", "nope"));
        n.never();
        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", uint256(1)));
        n.sure(3);
        n.sure(4);
    }

    function test_approve_log() public {
        vm.recordLogs();
        n.approve(address(0xCAFE), 11);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs.length, 1);
        assertEq(logs[0].topics[0], keccak256("Approval(address,address,uint256)"));
        assertEq(logs[0].topics[1], bytes32(uint256(uint160(address(this)))));
        assertEq(logs[0].topics[2], bytes32(uint256(uint160(address(0xCAFE)))));
        assertEq(logs[0].data, abi.encode(uint256(11)));
    }

    /// The exact `Error(string)` layout the model's `errorStringBytes` produces.
    function test_error_string_layout() public {
        (bool ok, bytes memory ret) = address(n).call(abi.encodeWithSignature("needs(uint256)", 0));
        assertFalse(ok);
        bytes memory expected = abi.encodePacked(bytes4(0x08c379a0), uint256(32), uint256(9),
            bytes32("too small"));
        assertEq(ret, expected);
    }
}
