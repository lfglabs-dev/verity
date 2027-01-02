"""Positive controls and located rejections for `try` inside internal helpers (#3265).

Admitted (positive controls, via-IR and legacy): the `try` forms a root function admits, in a helper
with one scalar result, in its loops, and around a returned `string memory` when no clause returns.
`check_try_in_helper.py` runs the scalar shapes A/B/C. Each neighbour that stays rejected sits
beside its accepted twin and fails with an exact `Fixture.sol:line:column` diagnostic: an unnamed
result with a clause that falls off the end of the helper (solc returns zero), a self-call, several
return values, a reassigned reason, a returning clause in a helper with a `string memory` result, and
a helper with a `try` beside a sibling that reads what the call can change. Statements copied into
the branches of consecutive `if` or `try` statements are rejected above a size bound, at the
statement that exceeds it, instead of exhausting Lean's recursion depth without a location.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

RUN = """    function run(address target, uint256 value) external {
        last = _run(target, value);
    }
"""


def helper(body, result='uint256'):
    """`run` stores the result of the helper with this body."""
    return (f'    function _run(address target, uint256 value) internal returns ({result}) {{\n'
            f'        {body}\n    }}\n' + RUN)


def caller(statements):
    """`run` with these statements beside the accepted helper `_try`."""
    return ("""    function _try(address target, uint256 value) internal returns (uint256) {
        try ITarget(target).next(value) returns (uint256 v) { return v; } catch { return 0; }
    }
    function _add(uint256 a, uint256 b) internal pure returns (uint256) { return a + b; }
    function run(address target, uint256 value) external {
        """ + statements + '\n    }\n')


def text_helper(body):
    return (f'    function _text(address target, uint256 value) internal returns (string memory) {{\n'
            f'        {body}\n    }}\n'
            '    function run(address target, uint256 value) external {\n'
            '        emit Text(_text(target, value));\n    }\n')


def void_helper(body):
    return (f'    function _run(uint256 value) internal {{\n        {body}\n    }}\n'
            '    function run(address, uint256 value) external {\n        _run(value);\n    }\n')


def copies(count, statement):
    """`count` statements in a row, each copying what follows into its two branches."""
    return ' '.join(statement(i) for i in range(count))


def try_copy(i):
    return (f'try ITarget(target).next(value + {i}) returns (uint256 v) '
            f'{{ if (v == 7) return {i}; r += v; }} catch {{ r += {i}; }}')


def if_copy(i):
    return f'if (value > {i}) {{ if (value == {100 + i}) return; last += {i}; }} else {{ last += 2; }}'


COPIED = 'the statements after this one are copied into each of its 2 branches that fall through'
STRUCT = """    struct Point {{ uint256 a; uint256 b; }}
    function _point(address target, uint256 value) internal returns (Point memory) {{
        {}
    }}
    function run(address target, uint256 value) external {{
        Point memory p = _point(target, value);
        last = p.a + p.b;
    }}
"""
NEXT = 'try ITarget(target).next(value) returns (uint256 v) '
# name, contract members, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('both-return', helper(NEXT + '{ return v; } catch { return 0; }'), None),
    ('named-falls-through', helper(NEXT + '{ r = v; } catch { }', 'uint256 r'), None),
    ('unnamed-falls-through', helper(NEXT + '{ return v; } catch { last = 1; }'),
     (NEXT, 'TryStatement', 'inlined helper does not return on every path')),
    ('unnamed-continues', helper(NEXT + '{ return v; } catch { last = 1; } return 2;'), None),
    ('assembly-clause-continues', helper(NEXT + '{ return v; } catch { assembly { sstore(0, 7) } } '
                                         'return 2;'),
     ('return 2;', 'Return', 'statement after helper result')),
    ('assembly-clause-named', helper(NEXT + '{ return v; } catch { assembly { sstore(0, 7) } } '
                                     'return 2;', 'uint256 r'), None),
    ('struct-result', STRUCT.format(NEXT + '{ return Point(v, 1); } catch { return Point(value, 2); }'),
     None),
    ('struct-falls-through', STRUCT.format(NEXT + '{ return Point(v, 1); } catch { last = 1; }'),
     ('function _point', 'FunctionDefinition', 'inlined struct helper does not return on every path')),
    ('six-try-copies', helper(copies(6, try_copy), 'uint256 r'), None),
    ('eight-try-copies', helper(copies(8, try_copy), 'uint256 r'),
     (try_copy(1), 'TryStatement', COPIED)),
    ('eight-if-copies', void_helper(copies(8, if_copy)), None),
    ('ten-if-copies', void_helper(copies(10, if_copy)),
     (if_copy(1), 'IfStatement', COPIED)),
    ('self-call', helper('try this.next(value) returns (uint256 v) { return v; } catch { return 0; }')
     + '    function next(uint256 x) external pure returns (uint256) { return x; }\n',
     ('try this.next', 'TryStatement', 'try/catch of an external self-call `this.f(...)` '
      'requires call semantics and is outside this slice')),
    ('two-values', helper('try ITarget(target).pair() returns (uint256 a, uint256) { return a; } '
                          'catch { return 0; }'),
     ('try ITarget', 'TryStatement',
      'external try/catch of a function with several return values is unsupported')),
    ('bytes-reason', helper(NEXT + '{ return v; } catch (bytes memory why) { return why.length; }'),
     None),
    ('reassigned-reason', helper(NEXT + '{ return v; } catch (bytes memory why) '
                                 '{ why = ""; return why.length; }'),
     ('bytes memory why', 'VariableDeclaration',
      'reassigned call return data locals are outside this slice')),
    ('loop', helper('for (uint256 i = 0; i < 3; i++) { ' + NEXT +
                    '{ if (v == 1) continue; return v; } catch { break; } } return 7;'), None),
    ('loop-self-call', helper('for (uint256 i = 0; i < 3; i++) { try this.next(i) returns (uint256 v) '
                              '{ return v; } catch { break; } } return 7;')
     + '    function next(uint256 x) external pure returns (uint256) { return x; }\n',
     ('try this.next', 'TryStatement', 'try/catch of an external self-call `this.f(...)` '
      'requires call semantics and is outside this slice')),
    ('string-result', text_helper(NEXT + '{ last = v; } catch { last = 1; } return "ok";'), None),
    ('string-returning-clause', text_helper(NEXT + '{ last = v; } catch { return "no"; } return "ok";'),
     (NEXT, 'TryStatement', 'a returning try/catch in a string helper is outside this slice')),
    ('argument-beside-state-read', caller('last = _add(_try(target, value), last);'), None),
    ('beside-state-read', caller('last = _try(target, value) + last;'),
     ('_try(target, value) + last', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    ('in-require', caller('require(_try(target, value) > 1, "low");'), None),
    ('tuple', caller('(uint256 a, uint256 b) = (_try(target, value), value); last = a + b;'), None),
]

SOURCE_HEAD = '''// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ITarget {
    function next(uint256 x) external returns (uint256);
    function pair() external returns (uint256, uint256);
}

contract C {
    event Text(string text);

    uint256 private last;

'''


def source(members):
    return f'{SOURCE_HEAD}{members}}}\n'


def location(text, marker):
    start = text.index(marker)
    if text.find(marker, start + 1) >= 0:
        raise SystemExit(f'marker {marker!r} must occur exactly once')
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='try-in-helper-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    if args.only and args.only not in {name for name, _, _ in CASES}:
        parser.error(f'unknown case {args.only}')
    results = []
    for name, members, expected in CASES:
        if args.only and args.only != name:
            continue
        for via_ir in (True, False):
            pipeline = 'via-ir' if via_ir else 'legacy'
            directory = output / name / pipeline
            directory.mkdir(parents=True, exist_ok=True)
            text = source(members)
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {str(via_ir).lower()}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function run(address,uint256)
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=root, text=True, capture_output=True, timeout=300)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            if expected is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{name}: positive control failed [{pipeline}]\n{log}')
                diagnostic = None
            else:
                marker, construct, message = expected
                line, column = location(text, marker)
                diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                              f'[solidity-import:unsupported] {message}')
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    # `{name}: <reason>` is the prefix `check_memory_call_mutations.py` matches.
                    raise SystemExit(f'{name}: expected exact located rejection [{pipeline}] '
                                     f'{diagnostic!r}\n{log}')
            results.append({'case': name, 'pipeline': pipeline, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass try-in-helper-{name} [{pipeline}]', flush=True)
    print(f'try in helper rejections passed: {output}')


if __name__ == '__main__':
    main()
