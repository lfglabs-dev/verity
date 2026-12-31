"""A/B/C differential and rejection checks for assembly cursors into a fresh local buffer (#3265).

`YulBufferCursorSum.sol` writes decimal digits through a cursor spelled `add(add(buffer, 0x20), n)`
or `add(n, add(0x20, buffer))` and encodes the result before and after a memory buffer, a constant
and other such results. The rejections pin that the evaluation-order hazard is still raised when the
cursor points into another live buffer, adds two pointers or the buffer twice, is not a sum, adds
another cursor, or when the buffer was deleted or is the function's named result.
"""
import sys

from .check_yul_constant_binding import run

CONTRACT = 'YulBufferCursorSum'
SOURCES = ('YulBufferCursorSum.sol',)
WORDS = [0, 1, 7, 9, 10, 99, 100, 12345, 10**16 - 1, 10**32, 10**64, 2**255, 2**256 - 1]
HAZARD = 'memory bytes/string ABI encoding argument before a memory-writing sibling is unsupported'


def writer(cursor, results='bytes memory', before='bytes memory out = new bytes(1);', after='return out;'):
    """`_write(x, 0)` writes one byte through `ptr := <cursor>`, beside `label` on its left. It takes
    values only: a memory argument is a hazard whatever the cursor is. `other` is the buffer at `p`,
    so it can be `label`."""
    other = ('            bytes memory other;\n'
             '            assembly ("memory-safe") { other := p }\n') if 'other' in cursor else ''
    return ('contract C {\n'
            f'    function _write(uint256 p, uint256 n) internal pure returns ({results}) {{\n'
            '        unchecked {\n'
            f'            {before}\n{other}            uint256 ptr;\n'
            f'            assembly ("memory-safe") {{ {cursor} }}\n'
            '            assembly ("memory-safe") { mstore8(ptr, 0x58) }\n'
            f'            {after}\n        }}\n    }}\n'
            '    function f(uint256 x) external pure returns (string memory) {\n'
            '        bytes memory label = abi.encodePacked(x);\n'
            '        return string(abi.encodePacked(label, _write(x, 0)));\n    }\n}\n')


def rejected(name, *args, **kwargs):
    return (name, writer(*args, **kwargs), 'f(uint256)', 'label, _write(', HAZARD)


REJECTIONS = [
    ('own-buffer', writer('ptr := add(add(out, 0x20), n)'), 'f(uint256)', 'label, _write(', None),
    rejected('other-buffer', 'ptr := add(add(other, 0x20), n)'),
    rejected('other-buffer-flat', 'ptr := add(other, add(32, n))'),
    rejected('two-pointers', 'ptr := add(add(out, 0x20), other)'),
    rejected('buffer-twice', 'ptr := add(add(out, out), 0x20)'),
    rejected('difference', 'ptr := add(sub(out, n), 0x20)'),
    rejected('own-cursor', 'ptr := add(out, 0x20) ptr := add(out, ptr)'),
    rejected('either-buffer', 'ptr := add(add(out, 0x20), n) if n { ptr := add(add(other, 0x20), n) }'),
    # A named result is not a recognised buffer: no helper with one lowers beside assembly.
    rejected('named-result', 'ptr := add(add(out, 0x20), n)', 'bytes memory out', 'out = new bytes(1);', ''),
    rejected('deleted-buffer', 'ptr := add(add(out, 0x20), n)', 'bytes memory',
             'bytes memory out = new bytes(1); delete out;'),
]


if __name__ == '__main__':
    sys.exit(run(__doc__, 'yul-buffer-cursor-sum', CONTRACT, SOURCES, WORDS, REJECTIONS))
