// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

interface ITryTarget {
    function hit(uint256 x) external;
    function value(uint256 x) external returns (uint256);
}

/// External `try` statements with typed catch clauses. On failure solc dispatches on the
/// return data: `catch Error(string memory)` runs when the data is a decodable `Error(string)`
/// payload, `catch Panic(uint256)` when it is a `Panic(uint256)` payload of at least 36 bytes,
/// and otherwise the fallback clause runs or, without one, the return data is re-raised.
/// State is written before and inside the clauses, and the clauses log, so the caller's own
/// effects, the callee's rolled-back effects and the clause taken are all observable.
contract TryCatchClauseFixture {
    event Caught(uint256 kind, uint256 info);

    uint256 private count;
    uint256 private last;
    bytes32 private seen;

    /// `Error(string)` and a catch-all fallback; the reason is hashed, measured and logged.
    function errorOrAll(address t, uint256 x) external returns (uint256 r) {
        count += 1;
        try ITryTarget(t).hit(x) {
            r = 1;
        } catch Error(string memory reason) {
            last = bytes(reason).length;
            seen = keccak256(bytes(reason));
            emit Caught(2, bytes(reason).length);
            r = 2;
        } catch {
            last = 3;
            emit Caught(3, 0);
            r = 3;
        }
    }

    /// `Error(string)` alone: any other failure is re-raised with its complete return data.
    function errorOnly(address t, uint256 x) external returns (uint256 r) {
        count += 1;
        try ITryTarget(t).hit(x) {
            r = 1;
        } catch Error(string memory reason) {
            seen = keccak256(bytes(reason));
            r = 2;
        }
    }

    /// `Panic(uint256)` with a revert-data fallback, after a decoded `uint256` success.
    function panicOrBytes(address t, uint256 x) external returns (uint256) {
        count += 1;
        try ITryTarget(t).value(x) returns (uint256 v) {
            last = v;
            return v;
        } catch Panic(uint256 code) {
            last = code;
            return 1000 + (code % 1000);
        } catch (bytes memory data) {
            seen = keccak256(data);
            return 2000 + data.length;
        }
    }

    /// All three clauses; the panic code is unnamed. The fallback's revert data is allocated
    /// after whatever the `Error` decoder wrote, so its hash depends on that memory.
    function three(address t, uint256 x) external returns (uint256) {
        count += 1;
        try ITryTarget(t).value(x) returns (uint256 v) {
            return v;
        } catch Error(string memory reason) {
            seen = keccak256(abi.encodePacked(reason, x));
            return 3000 + bytes(reason).length;
        } catch Panic(uint256) {
            return 4000;
        } catch (bytes memory data) {
            seen = keccak256(abi.encodePacked(data, x));
            return 5000 + data.length;
        }
    }

    /// An unnamed reason (still decoded); the `Error` clause's allocation shifts the memory
    /// that the following `abi.encode` uses.
    function unnamed(address t, uint256 x) external returns (uint256 r) {
        count += 1;
        try ITryTarget(t).hit(x) {
            r = 1;
        } catch Error(string memory) {
            seen = keccak256(abi.encode(x, count));
            r = 2;
        } catch Panic(uint256 code) {
            r = 10 + (code % 100);
        }
    }

    /// The `Error` clause inside an inlined `void` helper.
    function viaHelper(address t, uint256 x) external returns (uint256) {
        count += 4;
        _probe(t, x);
        return last;
    }

    function _probe(address t, uint256 x) private {
        try ITryTarget(t).hit(x) {
            last = 1;
        } catch Error(string memory reason) {
            last = 100 + bytes(reason).length;
        } catch {
            last = 7;
        }
    }

    function read() external view returns (uint256, uint256, bytes32) {
        return (count, last, seen);
    }
}
