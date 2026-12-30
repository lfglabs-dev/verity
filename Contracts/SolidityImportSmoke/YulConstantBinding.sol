// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// The aliases swap the declared names, so a lookup by either name alone picks the wrong one.
import {FIRST as SECOND, SECOND as FIRST, THIRD as RENAMED} from "./YulConstantBindingValues.sol";

uint256 constant K = 7;

struct Box {
    uint256 v;
    uint256 w;
}

library LeftConstant {
    uint256 private constant K = 11;

    function read() internal pure returns (uint256 r) {
        assembly { r := K }
    }

    function nested() internal pure returns (uint256 r) {
        uint256 other = RightConstant.read();
        uint256 own;
        assembly { own := K }
        r = other * 1000 + own;
    }
}

library RightConstant {
    uint256 private constant K = 22;

    function read() internal pure returns (uint256 r) {
        assembly { r := K }
    }
}

library FileConstant {
    function read() internal pure returns (uint256 r) {
        assembly { r := K }
    }
}

library BytesConstant {
    bytes4 private constant K = 0xaabbccdd;

    function read() internal pure returns (bytes32 r) {
        assembly { r := K }
    }
}

library BoolConstant {
    bool private constant K = true;

    function read() internal pure returns (uint256 r) {
        assembly { r := K }
    }
}

library SignedConstant {
    int8 private constant K = -3;

    function read() internal pure returns (uint256 r) {
        assembly { r := K }
    }
}

library ReferencedConstant {
    uint256 private constant BASE = 33;
    uint256 private constant K = BASE;

    function read() internal pure returns (uint256 r) {
        assembly { r := K }
    }
}

library OtherBindings {
    function parameter(uint256 x) internal pure returns (uint256 r) {
        assembly { r := x }
    }

    function local() internal pure returns (uint256 r) {
        uint256 x = 9;
        assembly { r := x }
    }

    function slotWord(Box storage box) internal view returns (uint256 r) {
        assembly { r := sload(box.slot) }
    }
}

abstract contract BaseConstant {
    uint256 private constant K = 44;
    uint256 internal constant INHERITED = 55;
    Box internal box;

    function baseRead() internal pure returns (uint256 r) {
        assembly { r := K }
    }

    function boxSlot() internal pure returns (uint256 r) {
        assembly { r := box.slot }
    }
}

/// Every root reads a constant from assembly while another declaration of the same name is
/// in scope of a caller, a sibling helper, a base contract or an import alias.
contract YulConstantBinding is BaseConstant {
    uint256 private constant K = 66;
    Box internal pad;

    function callerParameter(uint256 K) external pure returns (uint256, uint256) {
        return (LeftConstant.read(), K);
    }

    function callerLocal(uint256 v) external pure returns (uint256 q) {
        uint256 K = v;
        q = LeftConstant.read() ^ K;
    }

    function callerResult(uint256 v) external pure returns (uint256 K) {
        K = v;
        K = LeftConstant.read() ^ K;
    }

    function siblings(uint256) external pure returns (uint256 q, uint256 s, uint256 t, uint256 f) {
        q = LeftConstant.read();
        s = RightConstant.read();
        t = baseRead();
        f = FileConstant.read();
        assembly { q := add(mul(q, 1000), K) }
    }

    function nested(uint256 K) external pure returns (uint256) {
        return LeftConstant.nested() ^ K;
    }

    function types(uint256 K) external pure returns (bytes32, uint256, uint256, uint256) {
        return (BytesConstant.read(), BoolConstant.read(), SignedConstant.read(),
            ReferencedConstant.read() ^ K);
    }

    function inherited(uint256 INHERITED) external pure returns (uint256) {
        return baseRead() ^ INHERITED;
    }

    function aliases(uint256) external pure returns (uint256 r, uint256 q) {
        assembly {
            r := FIRST
            q := SECOND
        }
    }

    // The local has the declared name of the constant read through the alias, in the same block.
    function aliasBesideLocal(uint256 v) external pure returns (uint256 r) {
        uint256 THIRD = v & 0xff;
        assembly { r := add(mul(RENAMED, 1000), THIRD) }
    }

    function yulFunction(uint256 v) external pure returns (uint256 r) {
        assembly {
            function shifted(a) -> z { z := add(a, K) }
            r := shifted(and(v, 0xff))
        }
    }

    function branches(uint256 v) external pure returns (uint256 r) {
        assembly {
            switch v
            case 0 { r := K }
            default { r := FIRST }
        }
    }

    function loop(uint256 v) external pure returns (uint256 K) {
        K = v & 0xff;
        for (uint256 i = 0; i < 3; i++) {
            uint256 t = LeftConstant.read();
            assembly { K := add(K, t) }
        }
    }

    function plainBindings(uint256 x) external pure returns (uint256, uint256) {
        return (OtherBindings.parameter(4) ^ x, OtherBindings.local() ^ x);
    }

    function storageSlots(uint256 v) external returns (uint256) {
        box.v = 100;
        pad.v = 200;
        Box storage box = pad;
        return (boxSlot() * 1000 + OtherBindings.slotWord(box)) ^ v;
    }

    // The parameter shares its name with the state variable whose slot `boxSlot` reads.
    function slotUnderParameter(uint256 box) external returns (uint256) {
        pad.v = box;
        return boxSlot() ^ box;
    }
}
