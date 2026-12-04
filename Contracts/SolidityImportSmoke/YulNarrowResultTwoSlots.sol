// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IYulNarrowResultTransfer {
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
    function approve(address spender, uint256 amount) external returns (bool);
}

interface IYulNarrowResultPairQuery {
    function pairOf(address account) external view returns (bool, uint32);
}

/// Yul writes to narrow named results and narrow locals keep the raw word, as solc does in
/// both pipelines: a later Yul read sees it, copies and internal arguments pass it on, and
/// Solidity consumers (`==`, `!`, conditions, storage, mapping keys, ABI encoding) clean it.
/// The pair helper writes a `bool` and a `uint32` result from two scratch words; `tryMul`
/// writes its `bool` result from a Yul expression and reads it back through a `bool`
/// parameter. Paired with `YulNarrowResultOneSlot.sol` (one state variable fewer).
library YulNarrowResultLib {
    function pair(uint256 a, uint256 b) internal pure returns (bool flag, uint32 width) {
        assembly ("memory-safe") {
            mstore(0x00, a)
            mstore(0x20, b)
            flag := mload(0x00)
            width := mload(0x20)
        }
    }

    function tryMul(uint256 a, uint256 b) internal pure returns (bool success, uint256 result) {
        unchecked {
            uint256 c = a * b;
            assembly ("memory-safe") {
                success := or(eq(div(c, a), b), iszero(a))
            }
            result = c * toUint(success);
        }
    }

    function toUint(bool b) internal pure returns (uint256 u) {
        assembly ("memory-safe") {
            u := iszero(iszero(b))
        }
    }

    function saturatingMul(uint256 a, uint256 b) internal pure returns (uint256) {
        (bool success, uint256 result) = tryMul(a, b);
        return ternary(success, result, type(uint256).max);
    }

    /// `condition ? a : b` without a branch; the `bool` reaches Yul through a parameter.
    function ternary(bool condition, uint256 a, uint256 b) internal pure returns (uint256) {
        unchecked {
            return b ^ ((a ^ b) * toUint(condition));
        }
    }

    /// The pair with the width cleared when it does not fit 32 bits.
    function clampedPair(uint256 a, uint256 b) internal pure returns (bool flag, uint32 width) {
        assembly ("memory-safe") {
            mstore(0x00, a)
            mstore(0x20, b)
            flag := mload(0x00)
            width := mload(0x20)
            width := mul(width, iszero(shr(32, width)))
        }
    }

    /// The pair from the two words a `staticcall` answers into the zeroed scratch space.
    function staticPair(address account) internal view returns (bool flag, uint32 width) {
        bytes memory data = abi.encodeCall(IYulNarrowResultPairQuery.pairOf, (account));
        assembly ("memory-safe") {
            mstore(0x00, 0x00)
            mstore(0x20, 0x00)
            if staticcall(gas(), account, add(data, 0x20), mload(data), 0x00, 0x40) {
                flag := mload(0x00)
                width := mload(0x20)
                width := mul(width, iszero(shr(32, width)))
            }
        }
    }

    /// The success of a value-free `call`: it returned the word 1, or no data from an account
    /// with code; the `bool` result is read back in Yul.
    function callFlag(address account, uint256 amount) internal returns (bool success) {
        assembly ("memory-safe") {
            let fmp := mload(0x40)
            mstore(0x00, amount)
            success := call(gas(), account, 0, 0x00, 0x20, 0x00, 0x20)
            if iszero(and(success, eq(mload(0x00), 1))) {
                success := and(success, and(iszero(returndatasize()), gt(extcodesize(account), 0)))
            }
            mstore(0x40, fmp)
        }
    }

    /// The success of a transfer-shaped `call`: the word 1, or no data from an account with
    /// code; a failed call's return data is bubbled when `bubble` is set.
    function transferFlag(address token, address to, uint256 amount, bool bubble)
        internal returns (bool success)
    {
        bytes4 selector = IYulNarrowResultTransfer.transfer.selector;
        assembly ("memory-safe") {
            let fmp := mload(0x40)
            mstore(0x00, selector)
            mstore(0x04, and(to, shr(96, not(0))))
            mstore(0x24, amount)
            success := call(gas(), token, 0, 0x00, 0x44, 0x00, 0x20)
            if iszero(and(success, eq(mload(0x00), 1))) {
                if and(iszero(success), bubble) {
                    returndatacopy(fmp, 0x00, returndatasize())
                    revert(fmp, returndatasize())
                }
                success := and(success, and(iszero(returndatasize()), gt(extcodesize(token), 0)))
            }
            mstore(0x40, fmp)
            mstore(0x60, 0)
        }
    }

    /// The success of a transferFrom-shaped `call` (writes `0x64` bytes, restoring `0x40` and `0x60`).
    function transferFromFlag(address token, address from, address to, uint256 amount, bool bubble)
        internal returns (bool success)
    {
        bytes4 selector = IYulNarrowResultTransfer.transferFrom.selector;
        assembly ("memory-safe") {
            let fmp := mload(0x40)
            mstore(0x00, selector)
            mstore(0x04, and(from, shr(96, not(0))))
            mstore(0x24, and(to, shr(96, not(0))))
            mstore(0x44, amount)
            success := call(gas(), token, 0, 0x00, 0x64, 0x00, 0x20)
            if iszero(and(success, eq(mload(0x00), 1))) {
                if and(iszero(success), bubble) {
                    returndatacopy(fmp, 0x00, returndatasize())
                    revert(fmp, returndatasize())
                }
                success := and(success, and(iszero(returndatasize()), gt(extcodesize(token), 0)))
            }
            mstore(0x40, fmp)
            mstore(0x60, 0)
        }
    }

    /// The success of an approve-shaped `call` (`0x44` bytes, restoring `0x40`).
    function approveFlag(address token, address spender, uint256 amount, bool bubble)
        internal returns (bool success)
    {
        bytes4 selector = IYulNarrowResultTransfer.approve.selector;
        assembly ("memory-safe") {
            let fmp := mload(0x40)
            mstore(0x00, selector)
            mstore(0x04, and(spender, shr(96, not(0))))
            mstore(0x24, amount)
            success := call(gas(), token, 0, 0x00, 0x44, 0x00, 0x20)
            if iszero(and(success, eq(mload(0x00), 1))) {
                if and(iszero(success), bubble) {
                    returndatacopy(fmp, 0x00, returndatasize())
                    revert(fmp, returndatasize())
                }
                success := and(success, and(iszero(returndatasize()), gt(extcodesize(token), 0)))
            }
            mstore(0x40, fmp)
        }
    }

    /// A single named `bool` result read back in Yul.
    function readBack(uint256 w) internal pure returns (bool flag) {
        assembly ("memory-safe") {
            flag := w
            flag := eq(flag, w)
        }
    }

    /// A single named `uint8` result written by Solidity arithmetic, then read in Yul.
    function square(uint8 a) internal pure returns (uint8 s) {
        unchecked {
            s = a * a;
        }
        assembly ("memory-safe") {
            s := shr(0, s)
        }
    }
}

contract YulNarrowResultTwoSlots {
    struct Entry {
        uint8 tag;
        bool flag;
    }

    mapping(bool => Entry) private marks;

    event Flag(bool indexed topic, bool data);
    uint256 private unrelated;

    function unused() external { unrelated = 1; }

    function pairWords(uint256 a, uint256 b) external pure returns (bool, uint32) {
        return YulNarrowResultLib.pair(a, b);
    }

    function pairRaw(uint256 a, uint256 b) external pure returns (uint256 r, uint256 q) {
        (bool flag, uint32 width) = YulNarrowResultLib.pair(a, b);
        assembly ("memory-safe") {
            r := flag
            q := width
        }
    }

    function pairUse(uint256 a, uint256 b) external pure returns (uint256) {
        (bool flag, uint32 width) = YulNarrowResultLib.pair(a, b);
        if (flag && width > 0) return uint256(width) + 1;
        return 0;
    }

    function clampedRaw(uint256 a, uint256 b) external pure returns (bool, uint32, uint256 r, uint256 q) {
        (bool flag, uint32 width) = YulNarrowResultLib.clampedPair(a, b);
        assembly ("memory-safe") {
            r := flag
            q := width
        }
        return (flag, width, r, q);
    }

    function queryPair(address account) external view returns (bool, uint32) {
        return YulNarrowResultLib.staticPair(account);
    }

    function sendFlag(address account, uint256 amount) external returns (bool) {
        return YulNarrowResultLib.callFlag(account, amount);
    }

    function transferChecked(address token, address to, uint256 amount) external {
        if (!YulNarrowResultLib.transferFlag(token, to, amount, true)) revert();
    }

    function transferFromChecked(address token, address from, address to, uint256 amount) external {
        if (!YulNarrowResultLib.transferFromFlag(token, from, to, amount, true)) revert();
    }

    function approveChecked(address token, address spender, uint256 amount) external {
        if (!YulNarrowResultLib.approveFlag(token, spender, amount, false)) revert();
    }

    /// A dirty `bool` into a packed storage member, an event, `abi.encode`, a memory array
    /// element and a comparison of two dirty words.
    function packedFlag(uint256 w) external returns (uint8, bool) {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        marks[true].tag = 5;
        marks[true].flag = b;
        return (marks[true].tag, marks[true].flag);
    }

    function emitFlag(uint256 w) external {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        emit Flag(b, b);
    }

    function encodedFlag(uint256 w) external pure returns (bytes32) {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        return keccak256(abi.encode(b));
    }

    function arrayFlag(uint256 w) external pure returns (bool[] memory a) {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        a = new bool[](1);
        a[0] = b;
    }

    function sameFlag(uint256 w, uint256 v) external pure returns (bool) {
        bool b;
        bool c;
        assembly ("memory-safe") {
            b := w
            c := v
        }
        return b == c;
    }

    function mulSat(uint256 a, uint256 b) external pure returns (uint256) {
        return YulNarrowResultLib.saturatingMul(a, b);
    }

    function mulTry(uint256 a, uint256 b) external pure returns (bool, uint256) {
        return YulNarrowResultLib.tryMul(a, b);
    }

    function readBackRaw(uint256 w) external pure returns (uint256 r) {
        bool flag = YulNarrowResultLib.readBack(w);
        assembly ("memory-safe") {
            r := flag
        }
    }

    function squareRaw(uint8 a) external pure returns (uint256 r) {
        uint8 s = YulNarrowResultLib.square(a);
        assembly ("memory-safe") {
            r := s
        }
    }

    function localWord(uint256 w) external pure returns (bool flag, uint256 raw, uint256 copied) {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        flag = b;
        bool c = b;
        assembly ("memory-safe") {
            raw := b
            copied := c
        }
    }

    function localUses(uint256 w) external pure returns (uint256 r) {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        bool n = !b;
        bool c = true && b;
        uint256 notWord;
        uint256 andWord;
        assembly ("memory-safe") {
            notWord := n
            andWord := c
        }
        r = (b == true ? 1 : 0) + (b ? 10 : 0) + notWord * 100 + andWord * 1000;
    }

    function localKey(uint256 w) external returns (uint256) {
        bool b;
        assembly ("memory-safe") {
            b := w
        }
        marks[b].tag = 7;
        return marks[true].tag;
    }
}
