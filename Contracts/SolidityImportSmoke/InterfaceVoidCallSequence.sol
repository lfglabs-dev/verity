// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface INotified {
    function ping(uint256 amount) external;
    function relay(address caller, bytes calldata data) external;
    function poke() external;
    function fund(address to, uint128 amount, bool flag) external payable;
    enum Kind { First, Second }
    function notifyKind(address to, uint256 value, Kind kind) external;
    function notifyWord(address to, Kind kind) external returns (bytes32);
    function notifyFirst(Kind kind, uint256 value, uint256 count) external;
    function notifyData(bytes calldata data, Kind kind, uint256 count) external;
    function notifyPayable(address payable to, uint256 value) external;
    function setFlag(address to, bool flag) external;
    function flag() external view returns (bool);
    function notifyPayableWord(address payable to, Kind kind) external returns (bytes32);
}

/// Typed external calls to functions without return values, as whole expression
/// statements: scalar, `enum`, calldata-bytes (`msg.data` and a parameter) and empty
/// argument lists, and a `payable` function called without value; and one `nonpayable`
/// call with a `bytes32` result and an `enum` argument. solc reverts with no data when
/// the target has no code, forwards a failed call's return data and ignores a successful
/// call's return data. State is written before each call, so every call is trailing.
/// The `try*` functions catch the same calls with a catch-all clause.
contract InterfaceVoidCallFixture {
    uint256 private calls;
    uint256 private lastAmount;

    function ping(address target, uint256 amount) external {
        calls += 1;
        lastAmount = amount;
        INotified(target).ping(amount);
    }

    function relay(address target) external {
        calls += 1;
        INotified(target).relay(msg.sender, msg.data);
    }

    function relayData(address target, bytes calldata data) external {
        calls += 1;
        INotified(target).relay(msg.sender, data);
    }

    function poke(address target) external {
        INotified(target).poke();
    }

    function fund(address target, uint128 amount) external {
        lastAmount = amount;
        INotified(target).fund({flag: amount % 2 == 1, amount: amount, to: target});
    }

    /// An external `view` call made inside an internal `view` helper, used as an
    /// ABI-encoding argument to a void external call. The helper reads no storage enum of
    /// this contract, so the argument is not effectful and the call lowers normally.
    function externalFlag(address oracle) internal view returns (bool) {
        return INotified(oracle).flag();
    }

    function notifyFlag(address target, address oracle) external {
        calls += 1;
        INotified(target).setFlag(msg.sender, externalFlag(oracle));
    }

    function signal(address target, address to, uint8 raw) external {
        calls += 1;
        INotified.Kind kind = INotified.Kind(raw);
        INotified(target).notifyKind(to, lastAmount, kind);
    }

    /// A `nonpayable` function with a `bytes32` result: solc expects return data, so it
    /// skips the code check and reverts with no data on fewer than 32 return bytes.
    function signalWord(address target, address to, uint8 raw) external returns (bytes32) {
        calls += 1;
        INotified.Kind kind = INotified.Kind(raw);
        bytes32 word = INotified(target).notifyWord(to, kind);
        return word;
    }

    /// An `enum` conversion as a whole argument: solc converts `raw` at the argument's
    /// position and panics with 0x21 when it is out of range, before the code check and
    /// the call (rolling back the write above). The selector encodes the enum as `uint8`.
    function castSignal(address target, address to, uint8 raw) external {
        calls += 1;
        INotified(target).notifyKind(to, lastAmount, INotified.Kind(raw));
    }

    function castSignalWord(address target, address to, uint8 raw) external returns (bytes32) {
        calls += 1;
        return INotified(target).notifyWord(to, INotified.Kind(raw));
    }

    /// Arguments run left to right: the conversion (Panic 0x21), checked addition (Panic
    /// 0x11), then the increment; the first failing one decides the revert.
    function castFirst(address target, uint8 raw, uint256 extra) external {
        INotified(target).notifyFirst(INotified.Kind(raw), lastAmount + extra, ++calls);
    }

    /// Beside a dynamic `bytes` argument the conversion still runs at its position, before
    /// the increment and the encoding.
    function castRelay(address target, bytes calldata data, uint8 raw) external {
        INotified(target).notifyData(data, INotified.Kind(raw), ++calls);
    }

    /// The checked addition runs before the conversion.
    function castLast(address target, uint8 raw, uint256 extra) external {
        calls += 1;
        INotified(target).notifyKind(target, lastAmount + extra, INotified.Kind(raw));
    }

    /// `address payable` parameters encode as `address` words, in the selector too.
    function payTo(address target, address payable to) external {
        calls += 1;
        INotified(target).notifyPayable(to, calls);
    }

    function payToWord(address target, address to, uint8 raw) external returns (bytes32) {
        calls += 1;
        return INotified(target).notifyPayableWord(payable(to), INotified.Kind(raw));
    }

    /// `try` of a function without return values, with a catch-all clause: a successful
    /// call runs the success clause whatever its return data (none is decoded), a failed
    /// call runs the catch clause, and an account without code reverts uncaught with no
    /// data. The callee may re-enter, so state is written before the call and nothing
    /// after it reads or writes storage.
    function tryPing(address target, uint256 amount) external {
        calls += 1;
        lastAmount = amount;
        try INotified(target).ping(amount) {} catch {}
    }

    /// An `enum` conversion as a `try` call argument runs before the call: an
    /// out-of-range ordinal panics (0x21) uncaught, rolling back the write.
    function tryCast(address target, uint8 raw) external {
        calls += 1;
        try INotified(target).notifyKind(target, calls, INotified.Kind(raw)) {} catch {}
    }

    /// A `return` in the catch clause skips the continuation, which runs only after a
    /// successful call and computes with checked arithmetic on locals; calldata-bytes
    /// arguments.
    function tryRelay(address target, bytes calldata data) external returns (uint256) {
        calls += 1;
        uint256 code = 1;
        try INotified(target).relay(msg.sender, data) {
            code = 2;
        } catch {
            return 0;
        }
        return code + data.length;
    }

    /// Inlined `void` helpers as the last statement: empty clauses, and a `return` in the
    /// success clause with a revert in the catch clause.
    function tryPoke(address target, bool strict) external {
        calls += 7;
        if (strict) {
            pokeOrRevert(target);
        } else {
            pokeQuietly(target);
        }
    }

    function pokeQuietly(address target) private {
        try INotified(target).poke() {} catch {}
    }

    function pokeOrRevert(address target) private {
        try INotified(target).poke() {
            return;
        } catch {
            revert();
        }
    }

    function read() external view returns (uint256, uint256) {
        return (calls, lastAmount);
    }
}
