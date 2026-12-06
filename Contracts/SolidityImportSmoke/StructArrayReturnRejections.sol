// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// Fail-closed shapes beside `S[] memory` returns whose struct has `string`/`bytes` members.
contract StructArrayReturnRejections {
    struct Note {
        address account;
        string text;
    }

    struct Signed {
        int64 value;
        string text;
    }

    mapping(uint256 => Note) internal notes;
    struct SignedFlat {
        address account;
        int64 value;
    }

    mapping(uint256 => Signed) internal signeds;
    mapping(uint256 => SignedFlat) internal signedFlats;
    uint256 internal counter;

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function _make(uint256 n) internal pure returns (Note[] memory r) {
        r = new Note[](n);
    }

    function readMember(uint256 k) external view returns (address) {
        Note[] memory r = new Note[](1);
        r[0] = notes[k];
        return r[0].account;
    }

    function deleteElement(uint256 k) external view returns (Note[] memory r) {
        r = new Note[](1);
        r[0] = notes[k];
        delete r[0];
    }

    function statefulSource() external returns (Note[] memory r) {
        r = new Note[](1);
        r[0] = notes[_bump()];
    }

    function helperResult(uint256 n) external pure returns (Note[] memory r) {
        r = _make(n);
    }

    function constructorSource(uint256 k) external pure returns (Note[] memory r) {
        r = new Note[](1);
        r[0] = Note(address(uint160(k)), "x");
    }

    function signedMember(uint256 k) external view returns (Signed[] memory r) {
        r = new Signed[](1);
        r[0] = signeds[k];
    }

    function signedFlatMember(uint256 k) external view returns (SignedFlat[] memory r) {
        r = new SignedFlat[](1);
        r[0] = signedFlats[k];
    }

    function whileResetWithoutBreak(uint256 x, uint256 stopAt) external pure returns (uint256) {
        uint256 v = x;
        while (v != 0) {
            if (v == stopAt) {
                v = 0;
            }
            v >>= 1;
        }
        return v;
    }

    function whileResetPartialBreak(uint256 x, uint256 stopAt, bool flag) external pure returns (uint256) {
        uint256 v = x;
        while (v != 0) {
            if (v == stopAt) {
                v = 0;
                if (flag) {
                    break;
                }
            }
            v >>= 1;
        }
        return v;
    }

    struct MsgLink {
        address account;
        uint256 previous;
    }
    mapping(uint256 => MsgLink) internal msgLinks;

    function whileUnboundedLinkedList(uint256 currentMessageId) external view returns (uint256 n) {
        while (currentMessageId != 0) {
            MsgLink memory message = msgLinks[currentMessageId];
            if (message.account == address(0)) {
                currentMessageId = 0;
                break;
            }
            n++;
            currentMessageId = message.previous;
        }
    }
}
