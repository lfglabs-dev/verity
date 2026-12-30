"""A/B/C differential and rejection checks for internal overloads spread over base contracts (#3265).

solc names the overload it chose; the importer starts from it and dispatches by signature, as solc
does. Each overload and override leaves its own trace, so a call of another one diverges.
"""
import sys

from .check_yul_constant_binding import run

CONTRACT = 'CrossBaseOverload'
SOURCES = ('CrossBaseOverload.sol', 'CrossBaseOverloadFree.sol')
WORDS = [0, 1, 2, 7, 255, 256, 2**64 + 3, 2**160 - 1, 2**160 + 5, 2**255 + 2, 2**256 - 1]

AMBIGUOUS = 'ambiguous declaration'

REJECTIONS = [
    ('derived-overload-of-base-function',
     'abstract contract Base {\n    uint256 public x;\n'
     '    function claim(uint256 a) internal virtual { x = a; }\n}\n'
     'contract C is Base {\n    function claim() internal virtual { x += 1; }\n'
     '    function f(uint256 a) external { claim(); claim(a); }\n}\n',
     'f(uint256)', 'claim(); claim(a)', None),
    # An event is found by name in the model: overloads stay refused, even if one is emitted.
    ('derived-overload-of-base-event',
     'abstract contract Base {\n    event Noted(uint256 a);\n}\n'
     'contract C is Base {\n    event Noted(address a);\n'
     '    function f(uint256 a) external { emit Noted(a); }\n}\n',
     'f(uint256)', 'Noted(a);', AMBIGUOUS),
]


if __name__ == '__main__':
    sys.exit(run(__doc__, 'cross-base-overload', CONTRACT, SOURCES, WORDS, REJECTIONS))
