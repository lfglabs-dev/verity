"""A/B/C differential and rejection checks for storage arrays indexed by a narrow local that
assembly leaves with bits above its type (#3352).

Through via-IR solc compares such an index with the length as it stands, and raises `Panic(0x32)`
where the model, which cleans it, finds an element. A function that may index with one is refused
there. The legacy pipeline cleans the index first, so there the same functions import and agree.
"""
import argparse
from pathlib import Path
import sys
import tempfile

from .check_yul_constant_binding import campaign, run_rejections

CLEAN, DIRTY = 'DirtyStorageIndex', 'DirtyStorageIndexLegacy'
LOW = (0, 1, 2, 3, 4, 5, 7, 0xff)
WORDS = [*LOW, 0x100, 0x203, 0x1ff00, *(2**200 + n for n in LOW), *(2**255 + 2**16 + n for n in LOW),
         2**256 - 256]
MESSAGE = ('storage array index narrower than uint256 that inline assembly may leave with bits '
           'above its type')
STATE = ('struct S { uint256 a; uint256 b; } uint256[] internal arr; uint8[] internal a8; '
         'address[] internal ad; S[] internal st; uint256[5] internal fx; uint8 internal sv;')
DIRTY_LOCAL = 'uint8 v; assembly { v := x }'


def refused(name, before, statement, index, members='', parameters='uint256 x'):
    """`f` runs `before`, then `statement`, whose index access `index` via-IR must refuse."""
    types = ','.join(part.split()[0] for part in parameters.split(', '))
    source = (f'contract C {{\n    {STATE}\n    {members}\n    function f({parameters}) external '
              f'returns (uint256 r) {{\n        {before}\n        {statement}\n    }}\n}}\n')
    return name, source, f'f({types})', index, MESSAGE, ('via-ir',)


def admitted(name, before, statement, members=''):
    return refused(name, before, statement, 'contract', members)[:4] + (None,)


READ = ('r = arr[v];', 'arr[v]')
REJECTIONS = [
    refused('local-from-word', DIRTY_LOCAL, *READ),
    refused('local-from-calldata', 'uint8 v; assembly { v := calldataload(4) }', *READ),
    refused('local-from-memory', 'require(b.length > 31); uint8 v; assembly { v := mload(add(b, '
            '32)) }', *READ, parameters='uint256 x, bytes memory b'),
    refused('uint16-local', 'uint16 v; assembly { v := x }', *READ),
    refused('uint128-local', 'uint128 v; assembly { v := x }', *READ),
    refused('helper-result', '', 'r = arr[h(x)];', 'arr[h(x)]',
            'function h(uint256 x) internal pure returns (uint8 v) { assembly { v := x } }'),
    refused('helper-argument', DIRTY_LOCAL, 'r = g(v);', 'arr[i]',
            'function g(uint8 i) internal view returns (uint256) { return arr[i]; }'),
    refused('helper-returns-argument', DIRTY_LOCAL, 'r = arr[g(v)];', 'arr[g(v)]',
            'function g(uint8 i) internal pure returns (uint8) { return i; }'),
    refused('modifier-argument', DIRTY_LOCAL, 'r = g(v);', 'arr[i]',
            'modifier m(uint8 i) { require(arr[i] != 9); _; } '
            'function g(uint8 i) internal m(i) returns (uint256) { return 7; }'),
    refused('copied-local', DIRTY_LOCAL + ' uint8 z = v;', 'r = arr[z];', 'arr[z]'),
    refused('assigned-local', DIRTY_LOCAL + ' uint8 z; z = v;', 'r = arr[z];', 'arr[z]'),
    refused('assigned-from-pair', DIRTY_LOCAL + ' uint8 z; (r, z) = (x, v);', 'r = arr[z];',
            'arr[z]'),
    refused('assigned-before-assembly', 'uint8 v; for (uint256 i; i < 2; i++) { if (i == 1) r = '
            'arr[v]; assembly { v := x } }', '', 'arr[v]'),
    refused('ternary', DIRTY_LOCAL, 'r = arr[x > 5 ? v : 1];', 'arr[x'),
    refused('same-type-conversion', DIRTY_LOCAL, 'r = arr[uint8(v)];', 'arr[uint8(v)]'),
    refused('bitwise-or', DIRTY_LOCAL, 'r = arr[v | 1];', 'arr[v'),
    refused('old-value-of-increment', DIRTY_LOCAL, 'r = arr[v++];', 'arr[v'),
    refused('write', DIRTY_LOCAL, 'arr[v] = 9;', 'arr[v]'),
    refused('compound-write', DIRTY_LOCAL, 'arr[v] += 9;', 'arr[v]'),
    refused('increment', DIRTY_LOCAL, 'arr[v]++;', 'arr[v]'),
    refused('delete', DIRTY_LOCAL, 'delete arr[v];', 'arr[v]'),
    refused('read-after-pop', DIRTY_LOCAL + ' arr.pop();', *READ),
    refused('uint8-array', DIRTY_LOCAL, 'r = a8[v];', 'a8[v]'),
    refused('address-array', DIRTY_LOCAL, 'r = uint160(ad[v]);', 'ad[v]'),
    refused('struct-array', DIRTY_LOCAL, 'r = st[v].b;', 'st[v]'),
    refused('struct-array-pointer', DIRTY_LOCAL, 'S storage p = st[v]; r = p.b;', 'st[v]'),
    refused('fixed-array', DIRTY_LOCAL, 'r = fx[v];', 'fx[v]'),
    refused('fixed-array-write', DIRTY_LOCAL, 'fx[v] = 9;', 'fx[v]'),
    admitted('clean-parameter', 'uint256 w; assembly { w := x }', 'r = g(uint8(w));',
             'function g(uint8 i) internal view returns (uint256) { return arr[i]; }'),
    admitted('through-storage', DIRTY_LOCAL + ' sv = v;', 'r = arr[sv];'),
    admitted('other-local', DIRTY_LOCAL + ' uint8 z = uint8(x % 3);', 'r = arr[z] + v;'),
]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--only')
    args = parser.parse_args(argv)
    out = (args.output or Path(tempfile.mkdtemp(prefix='dirty-storage-index-', dir='.lake'))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.only is not None:
        run_rejections(out, REJECTIONS, args.only)
        return 0
    for contract, pipeline in ((CLEAN, 'via-ir'), (CLEAN, 'legacy'), (DIRTY, 'legacy')):
        if campaign(out / f'{contract}-{pipeline}', pipeline, contract, (f'{contract}.sol',), WORDS):
            raise SystemExit(f'dirty-storage-index divergence ({contract}, {pipeline}): {out}')
    run_rejections(out / 'rejections', REJECTIONS)
    print(f'dirty-storage-index passed (via-ir, legacy): {out}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
