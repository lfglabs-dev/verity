// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// `address(this).balance` beside a call that can pay the contract. Solidity reads the balance
// where it stands in evaluation order: a read on the left of the call (in a tuple, an argument
// list, a struct constructor, a custom error, a condition) sees the balance before the callee
// paid, a read after the call sees the payment. Binary operands follow the pipeline: via-IR
// evaluates the left operand first, legacy the right one. The callee
// (`ReentrantValueCallbackHook.sol` with flag bit 7) pays the contract through `receive` before
// it answers, so each order is visible in the returned words, the revert data or the stored
// words. The `...Control` functions read the balance into a local first, or after the call.
// A storage word and a transient word that a re-entrant callback (`markThenCall`) writes take the
// same positions, and an assignment operand stays an admitted sibling of the balance.
interface ISelfBalanceOrderTarget {
    function next() external returns (uint256);
}

contract SelfBalanceOrder {
    error BalanceAndAnswer(uint256 balance, uint256 answer);

    struct BalanceAndAnswerPair {
        uint256 balance;
        uint256 answer;
    }

    uint256 internal storedBalance;
    uint256 internal storedAnswer;
    uint256 transient internal transientBalance;

    receive() external payable {}

    function _combine(uint256 a, uint256 b) internal pure returns (uint256) {
        return a * 1000000 + b;
    }

    function _next(address t) internal returns (uint256) {
        return ISelfBalanceOrderTarget(t).next();
    }

    function _paramAfterCall(address t, uint256 balance) internal returns (uint256) {
        uint256 answer = ISelfBalanceOrderTarget(t).next();
        return _combine(balance, answer);
    }

    function tupleBalanceThenCall(address t) external returns (uint256, uint256) {
        return (address(this).balance, ISelfBalanceOrderTarget(t).next());
    }

    function tupleBalanceThenHelperCall(address t) external returns (uint256, uint256) {
        return (address(this).balance, _next(t));
    }

    function conditionalBalanceThenCall(address t, bool c) external returns (uint256, uint256) {
        return (c ? address(this).balance : 1, ISelfBalanceOrderTarget(t).next());
    }

    function structBalanceThenCall(address t) external returns (uint256, uint256) {
        BalanceAndAnswerPair memory pair =
            BalanceAndAnswerPair(address(this).balance, ISelfBalanceOrderTarget(t).next());
        return (pair.balance, pair.answer);
    }

    function errorBalanceThenCall(address t) external {
        revert BalanceAndAnswer(address(this).balance, ISelfBalanceOrderTarget(t).next());
    }

    function helperParameterAfterCall(address t) external returns (uint256) {
        return _paramAfterCall(t, address(this).balance);
    }

    function equalBalanceCall(address t) external returns (bool) {
        return address(this).balance == ISelfBalanceOrderTarget(t).next();
    }

    function lessBalanceHelperCall(address t) external returns (bool) {
        return address(this).balance < _next(t);
    }

    function requireBalanceNotCall(address t) external returns (uint256) {
        require(address(this).balance != ISelfBalanceOrderTarget(t).next(), "equal");
        return address(this).balance;
    }

    function tupleCallThenBalanceControl(address t) external returns (uint256, uint256) {
        return (ISelfBalanceOrderTarget(t).next(), address(this).balance);
    }

    function localBalanceThenCallControl(address t) external returns (uint256, uint256) {
        uint256 balance = address(this).balance;
        uint256 answer = ISelfBalanceOrderTarget(t).next();
        return (balance, answer);
    }

    function assignedLocalAfterCallControl(address t) external returns (uint256) {
        uint256 balance;
        balance = address(this).balance;
        ISelfBalanceOrderTarget(t).next();
        return balance;
    }

    function storedLocalAfterCallControl(address t) external {
        uint256 balance = address(this).balance;
        ISelfBalanceOrderTarget(t).next();
        storedBalance = balance;
    }

    function storeBalanceThenCallControl(address t) external {
        storedBalance = address(this).balance;
        storedAnswer = ISelfBalanceOrderTarget(t).next();
    }

    function tupleLocalCallThenBalanceControl(address t) external returns (uint256, uint256) {
        uint256 answer = ISelfBalanceOrderTarget(t).next();
        return (address(this).balance, answer);
    }

    function tupleStorageThenCall(address t) external returns (uint256, uint256) {
        return (storedBalance, ISelfBalanceOrderTarget(t).next());
    }

    function helperParameterStorageAfterCall(address t) external returns (uint256) {
        return _paramAfterCall(t, storedBalance);
    }

    function tupleTransientThenCall(address t) external returns (uint256, uint256) {
        return (transientBalance, ISelfBalanceOrderTarget(t).next());
    }

    function assignmentBesideBalance(uint256 v) external view returns (uint256) {
        uint256 x;
        return (x = v) + address(this).balance;
    }

    // The re-entrant callback: records the balance in storage and in transient storage, then
    // calls `t`.
    function markThenCall(address t) external {
        storedBalance = address(this).balance;
        transientBalance = address(this).balance;
        storedAnswer = ISelfBalanceOrderTarget(t).next();
    }

    function currentBalance() external view returns (uint256) {
        return address(this).balance;
    }
}
