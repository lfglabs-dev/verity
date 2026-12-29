// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Near misses of the admitted low-level `target.delegatecall(data)` declaration and of the
/// bound-length forwarding revert; each root must fail with its own located diagnostic.
contract LowLevelDelegatecallRejections {
    uint256 private stored;
    address private next;

    function gasOption(address target, bytes calldata data) external returns (bool) {
        (bool ok, ) = target.delegatecall{gas: 1000}(data);
        return ok;
    }

    function statementForm(address target, bytes calldata data) external {
        target.delegatecall(data);
    }

    /// A delegatecall's callee may rewrite any slot, so storage access after it stays rejected.
    function writeAfter(address target, bytes calldata data) external {
        (bool ok, ) = target.delegatecall(data);
        require(ok);
        stored = 1;
    }

    function rotate() internal returns (address) {
        next = msg.sender;
        return next;
    }

    function effectfulTarget(bytes calldata data) external returns (bool) {
        (bool ok, ) = rotate().delegatecall(data);
        return ok;
    }

    function reassignedLength(address target, bytes calldata data) external {
        (bool ok, bytes memory ret) = target.delegatecall(data);
        if (!ok) {
            assembly ("memory-safe") {
                let size := mload(ret)
                size := 4
                revert(add(32, ret), size)
            }
        }
    }

    function otherBuffer(address target, bytes calldata data, bytes memory other) external {
        (bool ok, bytes memory ret) = target.delegatecall(data);
        if (!ok) {
            assembly ("memory-safe") {
                let size := mload(other)
                revert(add(32, ret), size)
            }
        }
    }
}
