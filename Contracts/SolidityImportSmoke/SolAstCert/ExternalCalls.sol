// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IOracle {
    function price() external view returns (uint256);
    function isLive(address who) external view returns (bool);
    function ownerOf(uint256 id) external view returns (address);
    function ratio(uint256 num, uint256 den) external view returns (uint256);
    function quote(uint256 a, uint256 b) external view returns (uint256 lo, uint256 hi);
}

interface IRegistry {
    function set(uint256 x) external;
}

/// (g) Typed external calls. `view` calls returning one word are certified; the void call and
/// the two-word call are compiled by the importer through memory-encoded transports that have
/// no certificate rule yet.
contract ExternalCalls {
    uint256 public last;

    function readPrice(address o) external view returns (uint256) {
        return IOracle(o).price();
    }

    function readLive(address o, address who) external view returns (bool) {
        return IOracle(o).isLive(who);
    }

    function readOwner(address o, uint256 id) external view returns (address) {
        return IOracle(o).ownerOf(id);
    }

    function readRatio(address o, uint256 num, uint256 den) external view returns (uint256) {
        return IOracle(o).ratio(num, den);
    }

    function storePrice(address o) external {
        last = IOracle(o).price();
    }

    function sumPrices(address a, address b) external view returns (uint256) {
        uint256 x = IOracle(a).price();
        uint256 y = IOracle(b).price();
        return x + y;
    }

    function setRemote(address r, uint256 x) external {
        IRegistry(r).set(x);
    }

    function readQuote(address o, uint256 a, uint256 b) external view returns (uint256, uint256) {
        (uint256 lo, uint256 hi) = IOracle(o).quote(a, b);
        return (lo, hi);
    }
}
