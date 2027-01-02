// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// `Layout` reaches itself through `children`, whose value struct therefore cannot be resolved: the
/// importer drops that error and keeps the member out. `digest` also builds a `bytes` buffer, which
/// is lowered twice, and the second lowering is skipped after an unsupported construct.
contract NamespacedStructArrayMemberCollect {
    struct Child {
        Layout[2] pair;
    }

    struct Layout {
        mapping(uint256 => Child) children;
        uint256 total;
    }

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := 0x1000
        }
    }

    function digest(uint256 x) external view returns (bytes32) {
        bytes memory data = abi.encodePacked(x, _layout().total);
        return keccak256(data);
    }
}
