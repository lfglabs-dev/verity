// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract SequenceFixture {
    uint256 private pad;
    struct Row { uint32 ts; int56 delta; bool active; bytes4 tag; uint256 extra; }
    struct Compact { uint32 stamp; int56 delta; bool ready; uint160 acc; }
    Row[3] public rows;
    Compact[3] private compact;
    uint256 private tail;
    mapping(uint256 => Row) private ms; mapping(uint256 => mapping(uint256 => Compact)) private m2; Compact private plain;

    function _digest(Row memory r) internal pure returns (bytes32) { return keccak256(abi.encode(r.ts, r.delta, r.active, r.tag, r.extra)); }
    function _two(uint256 v) internal pure returns (uint32, uint32) { return (uint32(v), uint32(v + 1)); }
    function _bump(uint256 j) internal returns (uint256) { pad = j + 1; return j; }
    function change(uint256 x) external returns (uint256) {
        uint256 op = x % 10; uint256 v = x / 10; uint256 idx = v % 3;
        if (op == 0) {
            rows[idx].ts = uint32(v + 1); rows[idx].delta = int56(int256(v % 200) - 100);
            rows[idx].active = (v & 1) == 1; rows[idx].tag = bytes4(uint32((v << 8) | 0xa5));
            rows[idx].extra = v ^ 0x55aa;
            compact[idx].stamp = uint32(v + 7); compact[idx].delta = int56(int256(v % 120) - 60);
            compact[idx].ready = (v & 2) != 0; compact[idx].acc = uint160(v * 17 + 3);
            pad += 1; tail += idx + 1;
            return uint256(_digest(rows[idx])) ^ uint256(compact[idx].acc);
        }
        if (op == 1) {
            Row memory snap = rows[idx];
            rows[idx].delta = int56(int256(v % 100) - 50); rows[idx].active = !snap.active;
            bytes32 beforeHash = _digest(snap);
            snap = rows[(idx + 1) % 3];
            return uint256(beforeHash) ^ uint256(_digest(snap)) ^ uint256(_digest(rows[idx]));
        }
        if (op == 2) {
            rows[idx].ts += uint32(1 + (v % 5)); rows[idx].delta -= int56(int256(v % 7));
            uint32 oldTs = rows[idx].ts++; compact[idx].delta += 3; uint32 newStamp = ++compact[idx].stamp;
            return uint256(oldTs) + uint256(newStamp) + uint256(uint56(rows[idx].delta));
        }
        if (op == 3) { delete rows[idx].delta; delete compact[idx].ready; return uint256(rows[idx].ts) + uint256(uint32(rows[idx].tag)) + uint256(compact[idx].acc); }
        if (op == 4) {
            Row memory item = Row(uint32(v + 9), -int56(int256(v % 50)), (v & 1) == 1, bytes4(uint32(v * 3 + 1)), v + 11);
            rows[idx] = item; compact[idx] = Compact(uint32(v + 2), int56(int256(v % 30) - 15), true, uint160(v + 5));
            return uint256(_digest(rows[idx]));
        }
        if (op == 5) { uint256 dst = (v / 3) % 3; rows[dst] = rows[idx]; compact[dst] = compact[idx]; return uint256(_digest(rows[dst])) ^ uint256(compact[dst].stamp); }
        if (op == 6) { delete rows[idx]; delete compact[idx]; return uint256(rows[idx].ts) + uint256(compact[idx].stamp); }
        if (op == 7) {
            uint256 oob = 3 + ((v / 5) % 2); uint256 sub = v % 5;
            if (sub == 0) return rows[oob].ts; if (sub == 1) { rows[oob].delta = 1; return 1; }
            if (sub == 2) { delete compact[oob].ready; return 2; } if (sub == 3) { delete rows[oob]; return 3; }
            Row memory s = rows[oob]; return s.ts;
        }
        if (op == 8) {
            if (v < 2) { uint256 oob = 3; rows[oob].ts = uint32(100 / (v % 2)); return 0; }
            uint256 sub = v - 2;
            if (sub == 0) { uint256 k = 1; (k, rows[k].ts) = (3, uint32(v + 11)); return k + rows[1].ts; }
            if (sub == 1) { uint256 k = 0; (k, rows[k].ts) = (2, uint32(v + 21)); return k + rows[0].ts + rows[2].ts; }
            if (sub == 2) {
                (rows[1].ts, rows[1].ts) = _two(v);
                (rows[2].ts, rows[2].ts) = (uint32(v + 5), uint32(v + 9));
                (rows[0].ts, rows[0].delta) = (uint32(v + 7), int56(-9));
                return uint256(rows[1].ts) + rows[2].ts + rows[0].ts;
            }
            if (sub == 3) {
                rows[0].extra = 1; (rows[0].extra, rows[rows[0].extra % 3].ts) = (2, uint32(v + 33));
                return rows[0].extra + rows[1].ts + rows[2].ts;
            }
            if (sub == 4) {
                uint256 k = 0; uint256 j = 1; pad = 0;
                (ms[k].ts, rows[k++].extra) = (uint32(v + 41), j); (ms[k].extra, rows[k = j + 1].extra) = (v + 42, 5);
                (ms[pad].extra, rows[_bump(j)].extra) = (v + 43, 5); k = 0; (m2[k][j].stamp, rows[k++].extra) = (uint32(v + 44), 6);
                return uint256(ms[0].ts) + ms[0].extra + ms[1].extra + m2[0][1].stamp;
            }
            if (sub == 5) {
                uint256 k = 1; (k, ms[k].ts) = (2, uint32(v + 51)); (ms[0].ts, ms[0].ts) = _two(v + 52);
                (m2[0][1].stamp, m2[0][1].stamp) = _two(v + 53); (plain.stamp, plain.stamp) = _two(v + 54);
                return k + ms[1].ts + ms[0].ts + m2[0][1].stamp + plain.stamp;
            }
            uint256 k = sub % 3; uint256 j = (sub / 3) % 4; uint256 m = (sub / 12) % 3;
            if (m == 0) { (k, rows[k].ts) = (j, uint32(v)); return k + rows[sub % 3].ts; }
            if (m == 1) { (rows[k].ts, rows[j % 3].ts) = _two(v); return uint256(rows[k].ts) + rows[j % 3].ts; }
            (rows[k].extra, rows[rows[k].extra % 3].ts) = (v, uint32(j + 7));
            return rows[k].extra + rows[k].ts;
        }
        rows[0].ts = 777; compact[0].stamp = 888;
        require((v & 1) == 1, "struct fixed array rollback");
        return rows.length + compact.length;
    }

    function fail() external { rows[0].ts = 999; compact[0].acc = 999; require(false, "struct fixed array fail"); }
    function read() external view returns (uint256) {
        bytes32 acc = keccak256(abi.encode(pad, tail, rows.length, compact.length, plain.stamp, m2[0][1].stamp, m2[1][1].stamp));
        for (uint256 i = 0; i < rows.length; i++) {
            acc = keccak256(abi.encode(acc, rows[i].ts, rows[i].delta, rows[i].active, rows[i].tag,
                rows[i].extra, compact[i].stamp, compact[i].delta, compact[i].ready, compact[i].acc, ms[i].ts, ms[i].extra));
        }
        return uint256(acc);
    }
}
