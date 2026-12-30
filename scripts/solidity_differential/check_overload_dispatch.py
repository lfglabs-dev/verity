"""A/B/C differential check for the choice between overloads that take the same arguments (#3265).

A wrong choice or a skipped override still imports here, so the importer mutants of
`check_memory_call_mutations.py` run against this fixture and must diverge.
"""
import sys

from .check_yul_constant_binding import run

CONTRACT = 'OverloadDispatch'
SOURCES = ('OverloadDispatch.sol',)
WORDS = [0, 1, 7, 2**160 - 1, 2**160 + 5, 2**256 - 1]

REJECTIONS = [
    # Two overloads of one contract: the model finds an event by name, so neither is chosen.
    ('overloaded-event-in-one-contract',
     'contract C {\n    event Noted(uint256 a);\n    event Noted(uint256 a, uint256 b);\n'
     '    function f(uint256 a) external { emit Noted(a, 1); }\n}\n',
     'f(uint256)', 'Noted(a, 1);', 'ambiguous declaration'),
]

if __name__ == '__main__':
    sys.exit(run(__doc__, 'overload-dispatch', CONTRACT, SOURCES, WORDS, REJECTIONS))
