"""A/B/C differential and rejection checks for assembly loads of the words of a `bytes memory`
buffer (#3311).

An empty buffer has no first word: `mload(add(p, 32))` then reads whatever solc allocated next,
which the model does not mirror. Such a load imports only when its first byte is shown to lie in
the payload. solc does not clear what follows every kind of buffer either, so a buffer that is not
known to end in zeros needs all observed bytes in the payload; the events of the fixture and of the
rows below leave nonzero bytes where the next buffer goes.
"""
import sys

from .check_yul_constant_binding import run

CONTRACT = 'YulPayloadWordLoad'
SOURCES = ('YulPayloadWordLoad.sol',)
# Lengths 0, 1, 19, 20, 21, 31, 32 of `x % 33`, with high bytes set.
WORDS = [0, 1, 19, 20, 21, 31, 32] + [
    ((2**255 + 0x0102030405060708090a) // 33) * 33 + n for n in (0, 1, 19, 20, 21, 31, 32)]

MESSAGE = ('unsupported Yul builtin mload: byte-buffer read range is not proved within the '
           'payload')
LOAD = '{ r := mload(add(p, %s)) }'


def unguarded(name, parameters, before, offset='32', after='', members=''):
    """`f` loads at `offset` of `p` after `before`; the load must be refused there."""
    load = LOAD % offset
    types = ','.join(part.split()[0] for part in parameters.split(', ')) if parameters else ''
    return (name, f'contract C {{\n    {members}\n    function f({parameters}) external '
            f'returns (uint256 r) {{\n        {before}\n        assembly {load}\n        {after}\n'
            '    }\n}\n', f'f({types})', load[7:], MESSAGE)


def admitted(name, parameters, before, offset='32', after=''):
    return unguarded(name, parameters, before, offset, after)[:4] + (None,)


EVENT = ('event E(uint256 a, uint256 b, uint256 c, uint256 d); function fill() internal { uint256 '
         'm = type(uint256).max; emit E(m, m, m, m); } ')
SELECTOR = 'abi.encodeWithSelector(0x01020304, x)'


def after_event(name, value, offset='64', parameters='uint256 x', members='', message=MESSAGE,
                refused_by=None, before=''):
    """A word of a buffer created where an event left nonzero bytes."""
    row = unguarded(name, parameters, f'{before}fill(); bytes memory p = {value};'
                    f' if (p.length <= {int(offset) - 32}) return 1;', offset, members=EVENT + members)
    return (*row[:4], message, *([refused_by] if refused_by else []))


ENCODED = 'bytes memory e = abi.encode(uint256(7));'
LENGTH = 'r ^= e.length;'
REJECTIONS = [
    unguarded('empty-before-encoding', 'bytes memory p', ENCODED, after=LENGTH),
    unguarded('short-before-encoding-second-word', 'bytes memory p',
              'require(p.length != 0); ' + ENCODED, '64', LENGTH),
    unguarded('one-word-before-encoding-second-word', 'bytes memory p',
              'require(p.length >= 32); ' + ENCODED, '64', LENGTH),
    unguarded('empty-before-packed', 'bytes memory p',
              'bytes memory e = abi.encodePacked(uint256(7));', after=LENGTH),
    unguarded('empty-before-array', 'bytes memory p',
              'uint256[] memory e = new uint256[](3); e[0] = 7;', after=LENGTH),
    unguarded('empty-before-struct', 'bytes memory p', 'S memory e = S(7, 8);', after='r ^= e.a;',
              members='struct S { uint256 a; uint256 b; }'),
    unguarded('empty-before-literal', 'bytes memory p', 'bytes memory e = hex"070809";',
              after=LENGTH),
    unguarded('empty-before-storage-copy', 'bytes memory p', 'bytes memory e = s;', after=LENGTH,
              members='bytes internal s;'),
    unguarded('empty-before-event', 'bytes memory p', 'emit E(7, 8);',
              members='event E(uint256 a, uint256 b);'),
    unguarded('empty-before-parameter', 'bytes memory p, bytes memory e', '', after=LENGTH),
    unguarded('empty-calldata-copy', 'bytes calldata c', 'bytes memory p = c; ' + ENCODED,
              after=LENGTH),
    unguarded('empty-storage-copy', 'uint256 x', 'bytes memory p = s; ' + ENCODED, after=LENGTH,
              members='bytes internal s;'),
    unguarded('empty-helper-result', 'bytes calldata c', 'bytes memory p = h(c); ' + ENCODED,
              after=LENGTH, members='function h(bytes calldata d) internal pure returns '
              '(bytes memory) { return d; }'),
    unguarded('empty-literal', 'uint256 x', 'bytes memory p = hex""; ' + ENCODED, after=LENGTH),
    unguarded('empty-new', 'uint256 x', 'bytes memory p = new bytes(0); ' + ENCODED, after=LENGTH),
    unguarded('guard-on-other-buffer', 'bytes memory p, bytes memory q', 'require(q.length != 0);'),
    unguarded('tail-any-offset', 'bytes memory p, uint256 x', ENCODED, 'sub(x, 1)', LENGTH),
    unguarded('tail-below-length-word', 'bytes memory p', 'uint256 n = p.length; ' + ENCODED,
              'sub(n, 20)', LENGTH),
    unguarded('tail-past-payload', 'bytes memory p', 'uint256 n = p.length + 2; ' + ENCODED,
              'sub(n, 1)', LENGTH),
    unguarded('encoding-of-empty-third-word', 'bytes memory c',
              'bytes memory p = abi.encode(c); ' + ENCODED, '96', LENGTH),
    unguarded('call-data-second-word', '', 'bytes memory p = msg.data; ' + ENCODED, '64', LENGTH),
    unguarded('short-string-second-word', 'bytes32 v', 'bytes memory p = bytes(s(v)); ' + ENCODED +
              ' require(p.length > 32);', '64', LENGTH,
              'function s(bytes32 v) internal pure returns (string memory) { string memory t = new '
              'string(32); assembly ("memory-safe") { mstore(t, 200) mstore(add(t, 0x20), v) } '
              'return t; }')[:4] + ('unsupported Yul builtin mload: ShortStrings byte buffer',),
    # solc leaves the old bytes after these buffers, on both pipelines.
    after_event('selector-after-event', SELECTOR),
    after_event('signature-after-event', 'abi.encodeWithSignature("f(uint256)", x)'),
    after_event('encode-call-after-event', 'abi.encodeCall(this.g, (x))',
                members='function g(uint256) external {}'),
    after_event('selector-bytes-after-event', 'abi.encodeWithSelector(0x01020304, c)', '128',
                'bytes memory c'),
    after_event('selector-only-after-event', 'abi.encodeWithSelector(0x01020304)', '32'),
    after_event('selector-alias', 'q', before='fill(); bytes memory q = ' + SELECTOR + '; '),
    after_event('selector-helper-result', 'h(x)', members='function h(uint256 x) internal pure '
                'returns (bytes memory) { return ' + SELECTOR + '; }'),
    after_event('selector-helper-argument', 'h(' + SELECTOR + ')', members='function h(bytes '
                'memory b) internal pure returns (bytes memory) { return b; }'),
    after_event('selector-ternary', 'x > 5 ? ' + SELECTOR + ' : abi.encode(x, x)'),
    after_event('selector-reassigned', 'abi.encode(x, x); if (x > 5) p = ' + SELECTOR),
    after_event('packed-crossing-word', 'abi.encodePacked(uint8(x), x)'),
    after_event('packed-two-addresses', 'abi.encodePacked(address(uint160(x)), '
                'address(uint160(x)))'),
    after_event('packed-unknown-start', 'abi.encodePacked(c, uint16(7))', '32', 'bytes memory c'),
    after_event('concat-unknown-start', 'bytes.concat(c, bytes32(uint256(7)))', '64',
                'bytes memory c'),
    after_event('packed-storage-last', 'abi.encodePacked(uint8(7), s)', '32',
                members='bytes internal s;'),
    # Only the legacy pipeline leaves them after these.
    after_event('long-literal', "bytes('0123456789012345678901234567890123456789')",
                refused_by=('legacy',)),
    after_event('new-bytes', 'new bytes(40)', refused_by=('legacy',)),
    # These end in zeros.
    after_event('packed-selector', 'abi.encodePacked(' + SELECTOR + ')', message=None),
    after_event('packed-within-word', 'abi.encodePacked(uint64(x), uint128(x))', '32',
                message=None),
    after_event('packed-one-byte-last', 'abi.encodePacked(c, uint8(7))', '32', 'bytes memory c',
                message=None),
    after_event('ternary-of-padded', 'c.length > 40 ? c : bytes(hex"0102")', '32',
                'bytes memory c', message=None),
    after_event('encoding-after-event', 'abi.encode(c)', '128', 'bytes memory c', message=None),
    # Sources that are right for every length.
    admitted('last-parameter', 'bytes memory p', ''),
    admitted('guarded-by-branch', 'bytes memory p', ENCODED + ' if (p.length == 0) return 1;',
             after=LENGTH),
    admitted('guarded-by-require', 'bytes memory p', 'require(p.length > 32); ' + ENCODED, '64',
             LENGTH),
    admitted('guarded-tail', 'bytes memory p', 'uint256 n = p.length; require(n >= 20); ' +
             ENCODED, 'sub(n, 20)', LENGTH),
    admitted('guarded-slice', 'bytes calldata c', 'bytes memory p = c[1:]; ' + ENCODED +
             ' if (p.length == 0) return 1;', after=LENGTH),
    admitted('encoding-of-empty-second-word', 'bytes memory c',
             'bytes memory p = abi.encode(c); ' + ENCODED, '64', LENGTH),
]

if __name__ == '__main__':
    sys.exit(run(__doc__, 'yul-payload-word-load', CONTRACT, SOURCES, WORDS, REJECTIONS))
