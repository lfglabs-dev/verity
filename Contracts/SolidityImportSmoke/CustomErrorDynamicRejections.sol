// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// Custom-error parameter types outside the exact slice, and `require(c, E(...))` with a
// `string` argument whose evaluation has an effect: each rejects at a located node.
contract CustomErrorDynamicRejections {
    struct Pair {
        uint256 a;
        uint256 b;
    }

    error Words(uint256[] xs);
    error Texts(string[] xs);
    error FixedWords(uint256[2] xs);
    error PairError(Pair p);
    error TextAndWords(string s, uint256[] xs);
    error InvalidMessage(string message);

    uint256 private saved;
    string[] private textStore;
    uint256[2] private fixedStore;
    Pair private pairStore;

    function words(uint256[] calldata xs) external pure {
        revert Words(xs);
    }

    function texts() external view {
        revert Texts(textStore);
    }

    function fixedWords() external view {
        revert FixedWords(fixedStore);
    }

    function pair() external view {
        revert PairError(pairStore);
    }

    function textAndWords(string calldata s, uint256[] calldata xs) external pure {
        revert TextAndWords(s, xs);
    }

    function label(string calldata s) internal returns (string memory) {
        saved += 1;
        return s;
    }

    function requireComputed(bool ok, string calldata s) external {
        require(ok, InvalidMessage(string.concat(s, "!")));
    }

    function requireEffect(bool ok, string calldata s) external {
        require(ok, InvalidMessage(label(s)));
    }
}
