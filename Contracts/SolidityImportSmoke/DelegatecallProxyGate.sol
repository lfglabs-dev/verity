// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Every imported spelling of a DELEGATECALL must reach the proxy / upgradeability trust gate:
/// `--deny-proxy-upgradeability` refuses each root below and names it in the usage sites.
contract DelegatecallProxyGate {
    address private implementation;

    function setImplementation(address next) external {
        implementation = next;
    }

    function highLevel(address target, bytes calldata data) external returns (bool) {
        (bool ok, ) = target.delegatecall(data);
        return ok;
    }

    function inlineAssembly(address target, bytes memory data) external returns (bool ok) {
        assembly ("memory-safe") {
            ok := delegatecall(gas(), target, add(data, 0x20), mload(data), 0, 0)
        }
    }

    function selfDelegate(bytes calldata data) external returns (bool) {
        (bool ok, ) = address(this).delegatecall(data);
        return ok;
    }

    function forwardStored(bytes calldata data) external returns (bool) {
        (bool ok, ) = implementation.delegatecall(data);
        return ok;
    }

    function nested(address target, bytes calldata data, bool go) external returns (bool) {
        if (go) {
            (bool ok, ) = target.delegatecall(data);
            return ok;
        }
        return false;
    }

    function delegateTo(address target, bytes memory data) internal returns (bool) {
        (bool ok, ) = target.delegatecall(data);
        return ok;
    }

    function viaHelper(address target, bytes calldata data) external returns (bool) {
        return delegateTo(target, data);
    }

    fallback() external payable {
        (bool ok, ) = implementation.delegatecall(msg.data);
        require(ok);
    }
}

/// The same storage shape without any DELEGATECALL: the strict gate accepts it.
contract DelegatecallProxyGateFree {
    address private implementation;

    function setImplementation(address next) external {
        implementation = next;
    }

    function current() external view returns (address) {
        return implementation;
    }
}
