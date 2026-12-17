// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Reassigned storage pointer locals and elided flat memory struct tuple components.
// `x = 128 * v + 32 * b + 8 * a + c` selects case c with keys a, b (0..3) and value v.
// Cases 0 and 2 elide a flat memory struct in a tuple declaration and assignment; case 1
// elides a scalar between a named flat struct and a later scalar. Cases 3..7 reassign a
// storage pointer local straight-line (through library helpers on a nested mapping), under
// an `if`, inside a loop, after mutating the key local, and with `a == b` aliasing.
// `variants` covers pointer copies (one-key, two-key, raw-slot), mapping storage pointer
// locals, raw-slot pointer reassignment across distinct storage roots, and elided flat
// memory struct components of literal tuple declarations/assignments and a mixed
// conditional helper/literal branch. `subAlias` copies a nested sub-struct pointer at a
// nonzero word offset from a reassigned outer storage pointer and checks the copy freezes
// its slot before the outer pointer is rebound.
struct Item {
    uint256 x;
    address y;
}

struct Point {
    uint256 a;
    uint256 b;
    uint256 c;
}

struct Vault {
    mapping(uint256 => Item) items;
}

struct Bucket {
    mapping(uint256 => Point) items;
}

struct Inner {
    uint256 pad;
    uint256 z;
}

struct Outer {
    uint256 head;
    Inner sub;
}

struct NestedVault {
    mapping(uint256 => Outer) outers;
}

library ItemLib {
    function read(Item storage self) internal view returns (uint256) {
        return self.x + uint160(self.y);
    }

    function write(Item storage self, uint256 v) internal {
        self.x = v;
        self.y = address(uint160(v + 1));
    }
}

contract SequenceFixture {
    using ItemLib for Item;

    mapping(uint256 => Item) internal map;
    Vault internal vault;
    uint256 internal stamp;
    uint256 internal calls;

    function makePair(uint256 a, uint256 b) internal returns (Point memory p, uint256 z) {
        calls += 1;
        p = Point(a, b, a + b);
        z = a * 2 + b;
    }

    function makeTriple(uint256 a, uint256 b, uint256 c)
        internal
        returns (Point memory p, uint256 y, uint256 z)
    {
        calls += 1;
        p = Point(a, b, c);
        y = a + b;
        z = b + c;
    }

    function change(uint256 x) external returns (uint256) {
        uint256 c = x % 8;
        uint256 a = (x / 8) % 4;
        uint256 b = (x / 32) % 4;
        uint256 v = x / 128;
        if (c == 0) {
            (, uint256 z) = makePair(a, b);
            stamp = z + calls;
        }
        if (c == 1) {
            (Point memory s, , uint256 z) = makeTriple(a, b, v);
            stamp = s.a + s.b * 3 + s.c * 5 + z;
        }
        if (c == 2) {
            uint256 z;
            (, z) = makePair(a, b);
            stamp = z + calls;
        }
        if (c == 3) {
            Item storage p = vault.items[a];
            p.write(v);
            stamp = p.read();
            p = vault.items[b];
            stamp += p.read();
            p.write(v + 7);
            stamp += p.x;
        }
        if (c == 4) {
            Item storage p = map[a];
            p.x = v;
            if (a != 0) {
                p = map[b];
            }
            p.y = address(uint160(v + 2));
            stamp = map[a].x * 10 + uint160(map[b].y);
        }
        if (c == 5) {
            Item storage p = map[a];
            for (uint256 i = 0; i < 3; i++) {
                p = map[(a + i) % 4];
                p.x += v + i;
            }
            stamp = p.x + map[a].x;
        }
        if (c == 6) {
            uint256 k = a;
            Item storage p = map[k];
            k = b;
            p.x = v;
            stamp = map[a].x * 10 + map[b].x;
        }
        if (c == 7) {
            Item storage p = map[a];
            p.x = v;
            p = map[b];
            p.x = v + 1;
            stamp = map[a].x * 10 + map[b].x;
        }
        return stamp;
    }

    function variants(uint256 x) external returns (uint256) {
        uint256 c = x % 8;
        uint256 a = (x / 8) % 4;
        uint256 b = (x / 32) % 4;
        uint256 v = x / 128;
        if (c == 0) {
            Item storage p = map[a];
            Item storage q = p;
            p = map[b];
            p.x = v;
            q.x = v + 1;
            stamp = map[a].x * 10 + map[b].x;
        }
        if (c == 1) {
            Item storage p = grid[a][b];
            Item storage q = p;
            p = grid[b][a];
            p.x = v;
            q.x = v + 1;
            stamp = grid[a][b].x * 10 + grid[b][a].x;
        }
        if (c == 2) {
            Item storage p = vault.items[a];
            Item storage q = p;
            p = vault.items[b];
            p.x = v;
            q.x = v + 1;
            stamp = vault.items[a].x * 10 + vault.items[b].x;
        }
        if (c == 3) {
            mapping(uint256 => Point) storage row = rows[a];
            row[0].a = 1;
            row = rows[b];
            row[0].a = v;
            stamp = rows[a][0].a * 10 + rows[b][0].a;
        }
        if (c == 4) {
            Point storage p = leftBucket.items[a];
            p.a = 1;
            p = rightBucket.items[a];
            p.a = v;
            stamp = leftBucket.items[a].a * 10 + rightBucket.items[a].a;
        }
        if (c == 5) {
            (, uint256 z) = (Point(a, b, v), v + 1);
            stamp = z + 5;
        }
        if (c == 6) {
            uint256 z;
            (, z) = (Point(a, b, v), v + 2);
            stamp = z + 9;
        }
        if (c == 7) {
            uint256 z;
            (, z) = a > 0 ? makePair(a, b) : (Point(a, b, v), v + 3);
            stamp = z + calls;
        }
        return stamp;
    }

    function subAlias(uint256 x) external returns (uint256) {
        uint256 a = x % 4;
        uint256 b = (x / 4) % 4;
        uint256 v = x / 16;
        Outer storage p = nestedVault.outers[a];
        Inner storage q = p.sub;
        p = nestedVault.outers[b];
        p.sub.z = 1;
        q.z = v;
        stamp = nestedVault.outers[a].sub.z * 10 + nestedVault.outers[b].sub.z;
        return stamp;
    }

    function peek(uint256 k) external view returns (uint256) {
        return map[k].x * 10 + uint160(map[k].y);
    }

    function peekVault(uint256 k) external view returns (uint256) {
        return vault.items[k].x * 10 + uint160(vault.items[k].y);
    }

    // Extra storage declarations follow the original slots (stamp = 2, calls = 3).
    mapping(uint256 => mapping(uint256 => Item)) internal grid;
    mapping(uint256 => mapping(uint256 => Point)) internal rows;
    Bucket internal leftBucket;
    Bucket internal rightBucket;
    NestedVault internal nestedVault;
}
