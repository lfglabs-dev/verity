"""A/B/C differential and rejection checks for Yul `mstore8` (#3290).

One byte is written where the model tracks memory: a scratch word below 0x40, a word placed by
`mload(0x40)`, or a byte proved to lie in a byte buffer's payload. Any other address could be the
free-memory pointer, the zero slot, a length word or another allocation, and is refused.
"""
import sys

from .check_yul_constant_binding import run

CONTRACT = 'YulByteStore'
SOURCES = ('YulByteStore.sol',)
WORDS = [0, 1, 9, 10, 99, 100, 255, 256, 10**16 - 1, 10**16, 10**38 + 7, 2**255 + 2,
         10**77 - 1, 10**77, 2**256 - 1]

FIXED = 'Yul mstore8 requires a fixed address below 0x40'
TRACKED = 'Yul mstore8 at a computed address must stay inside memory the model tracks'
PAYLOAD = "Yul mstore8 at a computed address must be proved inside a byte buffer's payload"


def buffered(size, body):
    """`body` over a payload of `size` bytes that assembly can address."""
    return ('contract C {\n    function f(uint256 a) external pure returns (uint256 r) {\n'
            f'        unchecked {{\n            uint256 n = {size};\n'
            f'            bytes memory b = new bytes(n);\n{body}'
            '            r = uint256(keccak256(b));\n        }\n    }\n}\n')


def assembly(statement, size=None):
    if size is not None:
        return buffered(size, f'            assembly {{ {statement} }}\n')
    return ('contract C {\n    function f(uint256 a) external pure returns (uint256 r) {\n'
            f'        assembly {{ {statement} }}\n    }}\n}}\n')


def loop(count):
    """Writes one byte per iteration into a four-byte payload."""
    return buffered(4, f'            for (uint256 i = 0; i < {count}; i++) {{\n'
                       '                uint256 p;\n'
                       '                assembly { p := add(add(b, 32), i) mstore8(p, a) }\n'
                       '            }\n')


def cursor_loop(size):
    """Four digits written downwards from the end of the payload; the index is not read."""
    return buffered(size, '            uint256 p;\n            assembly { p := add(b, add(32, n)) }\n'
                          '            for (uint256 i = 0; i < 4; i++) {\n'
                          '                p--;\n'
                          '                assembly { mstore8(p, add(48, mod(a, 10))) }\n'
                          '                a /= 10;\n            }\n')


def split_loop(size, offset):
    """1,000 iterations that each compare `a` with other constants, then write at `offset`."""
    return buffered(size, '            for (uint256 i = 0; i < 1000; i++) {\n'
                          f'                uint256 k = {offset};\n'
                          '                if (a > i * 1000) { k += 1; }\n'
                          '                if (a < i * 500) { k += 2; }\n'
                          '                assembly { mstore8(add(add(b, 32), k), a) }\n'
                          '            }\n')


def row(name, source, message):
    return name, source, 'f(uint256)', 'mstore8(', message


REJECTIONS = [
    row('free-pointer-first-byte', assembly('mstore8(0x40, a) r := 1'), FIXED),
    row('free-pointer-last-byte', assembly('mstore8(0x5f, a) r := 1'), FIXED),
    row('zero-slot-last-byte', assembly('mstore8(0x7f, a) r := 1'), FIXED),
    row('fixed-heap-byte', assembly('mstore8(0x80, a) r := 1'), FIXED),
    row('fixed-huge-address', assembly(f'mstore8({2**160}, a) r := 1'), FIXED),
    row('shifted-huge-address', assembly('mstore8(shl(200, 1), a) r := 1'), TRACKED),
    row('argument-address', assembly('mstore8(a, 1) r := 1'), TRACKED),
    row('argument-offset', assembly('mstore8(add(mload(0x40), a), 1) r := 1'), TRACKED),
    row('arena-argument-offset', assembly('let p := mload(0x40) mstore(0x40, add(p, 0x40)) '
                                          'mstore(p, 1) mstore8(add(p, a), 0x5a) r := mload(p)'),
        TRACKED),
    row('payload-past-end', assembly('mstore8(add(b, 36), a)', 4), PAYLOAD),
    row('payload-length-word', assembly('mstore8(add(b, 31), a)', 4), PAYLOAD),
    row('payload-header', assembly('mstore8(b, a)', 4), PAYLOAD),
    row('payload-possibly-empty', assembly('mstore8(add(b, 32), a)', 'a & 7'), PAYLOAD),
    row('payload-argument-offset', assembly('mstore8(add(add(b, 32), a), 1)', 4), PAYLOAD),
    row('payload-loop-past-end', loop(5), PAYLOAD),
    row('payload-cursor-exact', cursor_loop(4), None),
    row('payload-cursor-below', cursor_loop(3), PAYLOAD),
    # One pass proves the first. The second needs its index, so every iteration, and has too many
    # paths: it is refused although the write is in bounds.
    row('payload-loop-one-pass', split_loop(4, 0), None),
    row('payload-loop-work-limit', split_loop(1100, 'i'), PAYLOAD),
]


if __name__ == '__main__':
    sys.exit(run(__doc__, 'yul-byte-store', CONTRACT, SOURCES, WORDS, REJECTIONS))
