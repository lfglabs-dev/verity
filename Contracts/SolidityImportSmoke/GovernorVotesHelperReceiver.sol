// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface IERC5805 {
    function getPastVotes(address account, uint256 timepoint) external view returns (uint256);
    function getPastTotalSupply(uint256 timepoint) external view returns (uint256);
    function pair(uint256 x) external view returns (uint256, uint256);
    function poke(uint256 x) external;
    function bump(uint256 x) external returns (uint256);
}

/// Synthetic OpenZeppelin `GovernorVotes` / `GovernorVotesQuorumFraction` fixture (#2838):
/// interface calls on a helper's returned interface (`token().getPastVotes(...)`,
/// `token().getPastTotalSupply(...)`) with both immutable and storage interface getters,
/// an unnamed `bytes memory` parameter in `_getVotes`, and reverting receiver vs reverting
/// argument evaluation-order checks across single-return, multi-return, void, and nonpayable
/// interface calls.
contract GovernorVotesHelperReceiver {
    error BadToken();

    IERC5805 private immutable _token;
    IERC5805 private _storageToken;
    uint256 private _quorumNumerator;

    constructor(IERC5805 tokenAddress) {
        _token = tokenAddress;
    }

    function setStorageToken(address nextToken) external {
        _storageToken = IERC5805(nextToken);
    }

    function setQuorumNumerator(uint256 nextNumerator) external {
        _quorumNumerator = nextNumerator;
    }

    function token() public view returns (IERC5805) {
        return _token;
    }

    function storageToken() public view returns (IERC5805) {
        return _storageToken;
    }

    function _tokenChecked(bool fail) internal view returns (IERC5805) {
        if (fail) revert BadToken();
        return _token;
    }

    function _storageTokenChecked(bool fail) internal view returns (IERC5805) {
        if (fail) revert BadToken();
        return _storageToken;
    }

    function _getVotes(
        address account,
        uint256 timepoint,
        bytes memory
    ) internal view returns (uint256) {
        return token().getPastVotes(account, timepoint);
    }

    function getVotes(address account, uint256 timepoint) public view returns (uint256) {
        return _getVotes(account, timepoint, "");
    }

    function getStorageVotes(address account, uint256 timepoint) public view returns (uint256) {
        return storageToken().getPastVotes(account, timepoint);
    }

    function quorum(uint256 timepoint) public view returns (uint256) {
        return (token().getPastTotalSupply(timepoint) * _quorumNumerator) / 100;
    }

    function storageQuorum(uint256 timepoint) public view returns (uint256) {
        return (storageToken().getPastTotalSupply(timepoint) * _quorumNumerator) / 100;
    }

    function checkedVotesOrder(bool fail, address account, uint256 z)
        external
        view
        returns (uint256)
    {
        return _tokenChecked(fail).getPastVotes(account, 100 / z);
    }

    function checkedStorageVotesOrder(bool fail, address account, uint256 z)
        external
        view
        returns (uint256)
    {
        return _storageTokenChecked(fail).getPastVotes(account, 100 / z);
    }

    function checkedPairOrder(bool fail, uint256 z) external view returns (uint256, uint256) {
        return _tokenChecked(fail).pair(100 / z);
    }

    function checkedPokeOrder(bool fail, uint256 z) external {
        _tokenChecked(fail).poke(100 / z);
    }

    function checkedBumpOrder(bool fail, uint256 z) external returns (uint256) {
        return _tokenChecked(fail).bump(100 / z);
    }
}

/// Fail-closed control: a stateful receiver helper inside a binary expression must stay rejected.
contract GovernorVotesStatefulReceiverRejection {
    IERC5805 private _token;
    uint256 public counter;

    function _tokenStateful() internal returns (IERC5805) {
        counter += 1;
        return _token;
    }

    function statefulInBinary(address account, uint256 timepoint) external returns (uint256) {
        return counter + _tokenStateful().getPastVotes(account, timepoint);
    }
}
