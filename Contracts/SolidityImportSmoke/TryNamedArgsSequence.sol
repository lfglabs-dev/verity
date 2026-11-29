// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

interface INamedTarget {
    function quote(uint256 a, uint256 b) external returns (uint256);
    function narrow(uint256 a, uint8 b) external returns (uint256);
    function hit(uint256 a, uint256 b, uint256 c) external;
}

/// External `try` calls whose named arguments are written out of declaration order. solc
/// evaluates them in the written order under via-IR and in declaration order under legacy
/// (the receiver first in both), so only shapes whose evaluation order is unobservable are
/// admitted: read-only arguments of which at most one can fail (a panic, or a calldata read
/// that solc validates), or a single effectful call among literals. The callee records its
/// calldata, so the encoded argument order is observable, and success, a decoding failure and
/// each catch clause are reachable.
contract TryNamedArgsFixture {
    uint256 private count;
    uint256 private ticks;
    uint256 private last;

    function _tick() internal returns (uint256) {
        ticks += 1;
        return ticks;
    }

    /// Read-only arguments, written `b` before `a`.
    function readOnly(address t, uint256 x, uint256 y) external returns (uint256 r) {
        count += 1;
        try INamedTarget(t).quote({b: y, a: x}) returns (uint256 v) {
            last = v;
            r = 1;
        } catch {
            r = 2;
        }
    }

    /// One argument can panic (`Panic(0x12)` when `y` is zero, before the call, uncaught).
    function onePanic(address t, uint256 x, uint256 y) external returns (uint256 r) {
        count += 1;
        try INamedTarget(t).quote({b: 100 / y, a: x}) returns (uint256 v) {
            last = v;
            r = 1;
        } catch (bytes memory data) {
            r = 2 + data.length;
        }
    }

    /// One effectful call among literals, written last of three, with typed clauses.
    function oneCall(address t) external returns (uint256 r) {
        count += 1;
        try INamedTarget(t).hit({c: _tick(), a: 7, b: 9}) {
            r = 1;
        } catch Error(string memory reason) {
            r = 3 + bytes(reason).length;
        } catch {
            r = 2;
        }
    }

    /// Three read-only arguments in a rotated order.
    function rotated(address t, uint256 x, uint256 y, uint256 z) external returns (uint256 r) {
        count += 1;
        try INamedTarget(t).hit({c: x, a: z, b: y}) {
            r = 1;
        } catch {
            r = 2;
        }
    }

    struct Narrow {
        uint8 x;
    }

    /// A calldata member, validated where it is read (a dirty `uint8` reverts with no data),
    /// beside a read-only argument that cannot fail.
    function calldataMember(address t, Narrow calldata p, uint256 y) external returns (uint256 r) {
        count += 1;
        try INamedTarget(t).narrow({b: p.x, a: y}) returns (uint256 v) {
            last = v;
            r = 1;
        } catch {
            r = 2;
        }
    }

    function read() external view returns (uint256, uint256, uint256) {
        return (count, ticks, last);
    }
}
