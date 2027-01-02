// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IKeyToken {
    function id() external view returns (uint256);
}

/// Mapping members of an ERC-7201 namespaced storage struct behind three and four keys: scalar,
/// packed-struct and dynamic-array values. `cube`, `grid` and `lists` take the same key type at
/// every level and small keys, so a swapped or dropped level reaches another written slot; the
/// other members mix address, bytes32, bytes4, uint8, int16, bool and contract keys, narrowed
/// from wider words or left dirty by inline assembly.
contract SequenceFixture {
    enum Tier {
        Low,
        Mid,
        High
    }

    struct Cell {
        uint128 amount;
        uint64 stamp;
        bool live;
        address owner;
    }

    /// @custom:storage-location erc7201:fixture.storage.MappingKeys
    struct Layout {
        uint64 head;
        uint64 tail;
        mapping(uint256 => mapping(uint256 => mapping(uint256 => uint256))) cube;
        mapping(address => mapping(bytes32 => mapping(uint8 => Cell))) cells;
        mapping(uint256 => mapping(uint256 => mapping(uint256 => mapping(uint256 => uint256)))) grid;
        mapping(bytes32 => mapping(int16 => mapping(bool => mapping(address => uint64)))) quotas;
        mapping(uint256 => mapping(uint256 => mapping(uint256 => address[]))) lists;
        mapping(IKeyToken => mapping(bytes4 => mapping(uint256 => bool))) flags;
        mapping(uint256 => mapping(Tier => mapping(Tier => Tier))) tiers;
        uint128 counter;
        bool flag;
    }

    // keccak256(abi.encode(uint256(keccak256("fixture.storage.MappingKeys")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant LOCATION = 0xcd87ad32bdf4f95817b811e34317f5fba90f99ac837ed5794f5e98891e2d7b00;

    event Changed(uint256 selector, uint256 value);

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    /// The innermost mapping of a three-key member as a one-key mapping reference.
    function _peek(mapping(uint256 => uint256) storage m, uint256 k) private view returns (uint256) {
        return m[k];
    }

    function change(uint256 x) external returns (uint256) {
        Layout storage $ = _layout();
        uint256 c = x % 10;
        uint256 a = (x / 10) % 3;
        uint256 b = (x / 30) % 3;
        uint256 d = (x / 90) % 3;
        uint256 v = x / 270;
        uint256 out;
        if (c == 0) {
            $.cube[a][b][d] = v + 1;
            out = $.cube[d][b][a] * 3 + $.cube[b][a][d];
        } else if (c == 1) {
            Cell storage p = $.cells[address(uint160(a))][bytes32(uint256(b))][uint8(d)];
            p.amount = uint128(x);
            p.live = !p.live;
            $.cells[address(uint160(a))][bytes32(uint256(b))][uint8(d)].stamp = uint64(v);
            $.cells[address(uint160(b))][bytes32(uint256(a))][uint8(d)].owner = msg.sender;
            out = p.amount + p.stamp;
        } else if (c == 2) {
            // Checked: the prefix's largest word overflows a non-zero entry.
            $.grid[a][b][d][v % 3] += x;
            $.grid[a][b][d][v % 3]++;
            out = $.grid[v % 3][d][b][a];
        } else if (c == 3) {
            // Keys narrowed from the whole word: address, int16 (negative too) and bool.
            $.quotas[bytes32(uint256(a))][int16(int256(x))][d == 1][address(uint160(x))] = uint64(x);
            $.quotas[bytes32(uint256(a))][int16(int256(b)) - 1][d == 1][address(uint160(b))] += uint64(v % 1000);
            out = $.quotas[bytes32(uint256(a))][int16(int256(x))][d == 1][address(uint160(x))];
        } else if (c == 4) {
            $.lists[a][b][d].push(address(uint160(0x100 + v)));
            out = $.lists[a][b][d].length * 1000 + $.lists[d][b][a].length;
        } else if (c == 5) {
            // Out of bounds past the length: Panic(0x32).
            out = uint160($.lists[a][b][d][v % 3]);
            $.lists[a][b][d][v % 3] = address(uint160(x));
        } else if (c == 6) {
            if (v % 2 == 0) {
                // Empty array: Panic(0x31).
                $.lists[a][b][d].pop();
            } else {
                delete $.lists[a][b][d];
            }
            address[] memory copy = $.lists[a][b][d];
            out = copy.length;
        } else if (c == 7) {
            // Between two entries whose keys are a permutation of each other.
            uint256 k = v % 2;
            $.cube[k][k + 1][k] = $.cube[k + 1][k][k] + 10;
            out = $.cube[k][k + 1][k] * 10 + $.cube[k][k][k + 1];
        } else if (c == 8) {
            IKeyToken token = IKeyToken(address(uint160(a)));
            bytes4 sig = bytes4(uint32(b) << 8);
            $.flags[token][sig][d] = !$.flags[token][sig][d];
            if (v % 2 == 1) {
                delete $.cube[a][b][d];
                delete $.cells[address(uint160(a))][bytes32(uint256(b))][uint8(d)];
            }
            out = $.flags[token][sig][d] ? 1 : 2;
        } else {
            Cell memory m = $.cells[address(uint160(a))][bytes32(uint256(b))][uint8(d)];
            m.stamp += 1;
            $.cells[address(uint160(b))][bytes32(uint256(d))][uint8(a)] = m;
            // A key with dirty upper bits: solc cleans it before hashing.
            uint8 dirty;
            assembly {
                dirty := or(shl(8, 0xabc), d)
            }
            $.cells[address(uint160(a))][bytes32(uint256(b))][dirty].amount = uint128(v);
            out = m.amount + _peek($.cube[a][b], d);
        }
        $.counter += 1;
        emit Changed(c, out);
        return out;
    }

    /// Advances `head` and returns it: a key or value with a storage effect.
    function _next() private returns (uint256) {
        Layout storage $ = _layout();
        $.head += 1;
        return $.head;
    }

    /// Order of effectful keys and values, and enum keys and values.
    function order(uint256 x) external returns (uint256) {
        Layout storage $ = _layout();
        uint256 c = x % 5;
        uint256 a = (x / 5) % 3;
        if (c == 0) {
            $.cube[_next() % 3][_next() % 3][$.head % 3] = x;
        } else if (c == 1) {
            $.cube[a][$.head % 3][2] = _next();
        } else if (c == 2) {
            // An out-of-range `Tier`: Panic(0x21).
            $.tiers[a][Tier(x % 4)][Tier.High] = Tier(a);
        } else if (c == 3) {
            // `head` is read before the keys advance it.
            $.grid[a][_next() % 3][_next() % 3][a] = $.head;
        } else {
            return uint256($.tiers[a][Tier.Low][Tier.High]) * 10 + uint256($.tiers[a][Tier(a)][Tier.High]);
        }
        return $.head;
    }

    function fail() external {
        Layout storage $ = _layout();
        $.cube[1][2][0] = 77;
        $.grid[0][1][2][0] = 78;
        $.lists[0][1][2].push(address(0xdead));
        $.cells[address(1)][bytes32(uint256(2))][0].amount = 9;
        revert("mapping keys rollback");
    }

    function cubeAt(uint256 a, uint256 b, uint256 d) external view returns (uint256) {
        return _layout().cube[a][b][d];
    }

    function cellAt(address a, bytes32 b, uint8 d) external view returns (uint256, uint256, bool, address) {
        Cell storage p = _layout().cells[a][b][d];
        return (p.amount, p.stamp, p.live, p.owner);
    }

    function quotaAt(bytes32 a, int16 b, bool d, address e) external view returns (uint64) {
        return _layout().quotas[a][b][d][e];
    }

    function listAt(uint256 a, uint256 b, uint256 d) external view returns (address[] memory) {
        return _layout().lists[a][b][d];
    }

    function read() external view returns (uint256) {
        Layout storage $ = _layout();
        uint256 acc = $.counter;
        unchecked {
            for (uint256 i = 0; i < 3; i++) {
                for (uint256 j = 0; j < 3; j++) {
                    for (uint256 k = 0; k < 3; k++) {
                        acc = acc * 31 + $.cube[i][j][k];
                        acc = acc * 31 + $.grid[i][j][k][(i + j) % 3];
                        acc = acc * 31 + $.lists[i][j][k].length;
                        Cell storage p = $.cells[address(uint160(i))][bytes32(uint256(j))][uint8(k)];
                        acc = acc * 31 + p.amount + p.stamp * 3 + (p.live ? 5 : 0);
                        acc = acc * 31 + uint160(p.owner);
                    }
                }
            }
        }
        return acc;
    }
}
