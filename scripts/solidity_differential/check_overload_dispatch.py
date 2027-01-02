"""A/B/C differential check for the choice between overloads that take the same arguments (#3265).

A wrong choice or a skipped override still imports here, so the importer mutants of
`check_memory_call_mutations.py` run against this fixture and must diverge.
"""
import sys

from .check_yul_constant_binding import run

CONTRACT = 'OverloadDispatch'
SOURCES = ('OverloadDispatch.sol',)
WORDS = [0, 1, 7, 2**160 - 1, 2**160 + 5, 2**256 - 1]

STATEFUL = 'stateful helper operands require explicit evaluation-order support'

REJECTIONS = [
    # The call runs another contract's nonpayable code, not the view function declared here.
    ('foreign-call-named-as-own-view',
     'interface I { function get(uint256 a) external returns (uint256); }\ncontract C {\n'
     '    uint256 internal s;\n    I internal immutable t;\n    constructor(I x) { t = x; }\n'
     '    function get(uint256 a) external view returns (uint256) { return s + a; }\n'
     '    function f(uint256 a) external returns (uint256) { return s * 3 + t.get(a); }\n}\n',
     'f(uint256)', 's * 3 + t.get(a)', STATEFUL),
    # The same when the contract implements the interface it calls elsewhere.
    ('foreign-call-of-implemented-interface',
     'interface I { function get(uint256 a) external returns (uint256); }\ncontract C is I {\n'
     '    uint256 internal s;\n    I internal immutable t;\n    constructor(I x) { t = x; }\n'
     '    function get(uint256 a) external view returns (uint256) { return s + a; }\n'
     '    function f(uint256 a) external returns (uint256) { return s * 3 + t.get(a); }\n}\n',
     'f(uint256)', 's * 3 + t.get(a)', STATEFUL),
    # A view call of another contract cannot write here, whatever this contract declares.
    ('foreign-view-call-named-as-own-writer',
     'interface I { function get(uint256 a) external view returns (uint256); }\ncontract C {\n'
     '    uint256 internal s;\n'
     '    function get(uint256 a) external returns (uint256) { s += a; return s; }\n'
     '    function f(uint256 a) external view returns (uint256) {\n'
     '        return I(address(uint160(a))).get(a) + s * 3;\n    }\n}\n',
     'f(uint256)', 'I(address(uint160(a))).get(a)', None),
    # Writes through its memory parameter; the contract's function of that signature does not.
    ('library-memory-writer-named-as-own-reader',
     'struct S { uint256 v; }\nlibrary L {\n    function f(S memory s) internal pure returns (uint256) '
     '{ unchecked { s.v += 7; } return s.v; }\n}\ncontract C {\n'
     '    function f(S memory q) internal pure returns (uint256) { return q.v; }\n'
     '    function f(uint256 a) external pure returns (uint256) {\n'
     '        S memory s = S(a);\n        unchecked { return L.f(s) + s.v * 3; }\n    }\n}\n',
     'f(uint256)', 'L.f(s) + s.v * 3',
     'memory-writing helper operands require explicit evaluation-order support'),
    # Two overloads of one contract: the model finds an event by name, so neither is chosen.
    ('overloaded-event-in-one-contract',
     'contract C {\n    event Noted(uint256 a);\n    event Noted(uint256 a, uint256 b);\n'
     '    function f(uint256 a) external { emit Noted(a, 1); }\n}\n',
     'f(uint256)', 'Noted(a, 1);', 'ambiguous declaration'),
]

if __name__ == '__main__':
    sys.exit(run(__doc__, 'overload-dispatch', CONTRACT, SOURCES, WORDS, REJECTIONS))
