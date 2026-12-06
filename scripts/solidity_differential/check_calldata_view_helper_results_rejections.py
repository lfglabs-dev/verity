"""Positive controls and located rejections for `bytes calldata` views set by inline assembly in
multi-return helpers (#3106).

Each case is imported on its own under the reporter's profile (solc 0.8.28, legacy, cancun, no
optimizer). A positive control must elaborate and leave an olean; a rejection must fail with the
exact `Fixture.sol:line:column` position, its construct and message, and leave no olean.

A view's offset and length are arbitrary words: every use that reads its bytes depends on how
each pipeline bounds them (via-IR reverts on a view past calldata, legacy runs out of gas copying
a huge one), so hashing, indexing, slicing, decoding, copying, re-encoding and passing a view on
are rejected. Yul `calldataload` at a view's offset is a positive control (any word is exact,
#3106), as is the issue's own `SliceTwo` source, verbatim. An unnamed view result, a `return` in
a helper with a view result, an elided tuple component next to a view, reassigning a view local
and forwarding a helper's views as a root function's results are outside the slice.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import tempfile

HEADER = '// SPDX-License-Identifier: MIT\npragma solidity 0.8.28;\n\ncontract C {\n'

HELPER = ('    function _views(bytes calldata blob) private pure\n'
          '        returns (bool ok, bytes calldata a, bytes calldata b)\n    {\n'
          '        assembly ("memory-safe") {\n'
          '            ok := iszero(lt(blob.length, 0x40))\n'
          '            a.offset := add(blob.offset, 0x20)\n'
          '            a.length := mul(ok, 0x20)\n'
          '            b.offset := blob.offset\n'
          '            b.length := sub(blob.length, 0x20)\n'
          '        }\n    }\n\n')

DECL = '        (bool ok, bytes calldata a, bytes calldata b) = _views(blob);\n'

# The reproduction of #3106, verbatim (`SliceTwoSequence.sol` is this with the pragma widened).
ISSUE_SOURCE = (
    '// SPDX-License-Identifier: MIT\n'
    'pragma solidity 0.8.28;\n'
    '\n'
    'contract SliceTwo {\n'
    '    /// abi.decode(blob, (bytes, bytes)) as calldata views, without reverting on malformed input.\n'
    '    function _slice2(bytes calldata blob) private pure returns (bool ok, bytes calldata a, bytes calldata b) {\n'
    '        assembly ("memory-safe") {\n'
    '            let base := blob.offset\n'
    '            let len := blob.length\n'
    '            ok := iszero(lt(len, 0x40))\n'
    '            let lim := sub(len, 0x20)\n'
    '            let o0 := mul(ok, calldataload(base))\n'
    '            ok := and(ok, iszero(gt(o0, lim)))\n'
    '            o0 := mul(ok, o0)\n'
    '            let l0 := calldataload(add(base, o0))\n'
    '            ok := and(ok, iszero(gt(l0, sub(lim, o0))))\n'
    '            let o1 := mul(ok, calldataload(add(base, 0x20)))\n'
    '            ok := and(ok, iszero(gt(o1, lim)))\n'
    '            o1 := mul(ok, o1)\n'
    '            let l1 := calldataload(add(base, o1))\n'
    '            ok := and(ok, iszero(gt(l1, sub(lim, o1))))\n'
    '            a.offset := add(add(base, o0), 0x20)\n'
    '            a.length := mul(ok, l0)\n'
    '            b.offset := add(add(base, o1), 0x20)\n'
    '            b.length := mul(ok, l1)\n'
    '        }\n'
    '    }\n'
    '\n'
    '    function lengths(bytes calldata blob) external pure returns (bool, uint256, uint256) {\n'
    '        (bool ok, bytes calldata a, bytes calldata b) = _slice2(blob);\n'
    '        return (ok, a.length, b.length);\n'
    '    }\n'
    '}\n')

VIEW_USE = ('a bytes calldata view set by inline assembly is limited to .length and Yul '
            '.offset/.length reads')


def root(returns, body, params='bytes calldata blob'):
    return (f'    function f({params}) external pure returns ({returns}) {{\n'
            + body + '    }\n')


# name, root parameter types (or a full signature), contract body (or a whole source),
# expected: None (positive control) or (marker, construct, message)
CASES = [
    ('lengths', 'bytes', HELPER + root('bool, uint256, uint256',
     DECL + '        return (ok, a.length, b.length);\n'), None),
    ('yul-reads', 'bytes', HELPER + root('uint256 o, uint256 l',
     DECL + '        assembly {\n            o := a.offset\n'
     '            l := add(b.length, b.offset)\n        }\n'), None),
    # The issue's exact source under the reporter's profile, `lengths(bytes)` of `SliceTwo`.
    ('issue-repro', 'lengths(bytes)', ISSUE_SOURCE, None),
    ('hash', 'bytes', HELPER + root('bytes32',
     DECL + '        return keccak256(a);\n'),
     ('a);\n', 'Identifier', VIEW_USE)),
    ('index', 'bytes', HELPER + root('bytes1',
     DECL + '        return a[0];\n'),
     ('a[0]', 'Identifier', VIEW_USE)),
    ('slice', 'bytes', HELPER + root('uint256',
     DECL + '        bytes calldata c = a[1:];\n        return c.length;\n'),
     ('a[1:]', 'IndexRangeAccess', 'expected a slice of a calldata parameter')),
    ('decode', 'bytes', HELPER + root('uint256',
     DECL + '        return abi.decode(a, (uint256));\n'),
     ('abi.decode', 'MemberAccess', 'abi.decode is outside this slice')),
    ('copy', 'bytes', HELPER + root('uint256',
     DECL + '        bytes memory m = a;\n        return m.length;\n'),
     ('a;\n', 'Identifier', VIEW_USE)),
    ('return-view', 'bytes', HELPER + root('bytes memory',
     DECL + '        return a;\n'),
     ('a;\n', 'Identifier', VIEW_USE)),
    ('pass-on', 'bytes', HELPER +
     '    function _len(bytes calldata v) private pure returns (uint256) {\n'
     '        return v.length;\n    }\n\n' + root('uint256',
     DECL + '        return _len(a);\n'),
     ('a);\n', 'Identifier', VIEW_USE)),
    ('calldataload-view', 'bytes', HELPER + root('uint256 w',
     DECL + '        assembly {\n            w := calldataload(a.offset)\n        }\n'), None),
    ('forward-root', 'bytes', HELPER +
     '    function f(bytes calldata blob) external pure returns (bool, bytes calldata, bytes calldata) {\n'
     '        return _views(blob);\n    }\n',
     ('_views(blob);\n', 'FunctionCall', 'tuple expression arity 5 does not match target arity 3')),
    ('elided', 'bytes', HELPER + root('uint256',
     '        (, bytes calldata a, bytes calldata b) = _views(blob);\n'
     '        return a.length + b.length;\n'),
     ('(, bytes calldata a', 'VariableDeclarationStatement',
      'an elided component of a tuple with a bytes calldata view result is outside this slice')),
    ('reassigned', 'bytes', HELPER + root('uint256',
     DECL + '        a = blob;\n        return a.length;\n'),
     ('bytes calldata a, bytes calldata b) = ', 'VariableDeclaration',
      'a reassigned bytes calldata view local is outside this slice')),
    ('unnamed-result', 'bytes',
     '    function _view(bytes calldata blob) private pure returns (bool, bytes calldata) {\n'
     '        return (true, blob);\n    }\n\n' + root('uint256',
     '        (bool ok, bytes calldata a) = _view(blob);\n        return a.length;\n'),
     ('bytes calldata) {', 'VariableDeclaration',
      'an unnamed bytes calldata result of a multi-return helper is outside this slice')),
    ('return-in-helper', 'bytes',
     '    function _view(bytes calldata blob) private pure returns (bool ok, bytes calldata a) {\n'
     '        assembly {\n            a.offset := blob.offset\n        }\n'
     '        return (true, blob);\n    }\n\n' + root('uint256',
     '        (bool ok, bytes calldata a) = _view(blob);\n        return a.length;\n'),
     ('function _view', 'FunctionDefinition',
      'a multi-return helper with a bytes calldata result must fall through (no return statement)')),
]


def location(text, marker):
    start = text.index(marker)
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    workspace = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='calldata-view-helper-results-rejections-',
                                    dir=workspace / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, signature, body, expected in CASES:
        if args.only and args.only != name:
            continue
        text = body if body.startswith('// SPDX') else HEADER + body + '}\n'
        contract = re.search(r'^contract (\w+)', text, re.M).group(1)
        function = signature if '(' in signature else f'f({signature})'
        directory = output / name
        directory.mkdir()
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false, optimizerRuns := none, bytecodeHash := "none" }}
  contract {contract}
  function {function}
''')
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=workspace, text=True, capture_output=True, timeout=300)
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise SystemExit(f'{name}: positive control failed\n{log}')
            diagnostic = None
        else:
            marker, construct, message = expected
            line, column = location(text, marker)
            diagnostic = f'Fixture.sol:{line}:{column}: {construct}: [solidity-import:unsupported] {message}'
            if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass calldata-view-helper-results-rejections-{name}', flush=True)
    print(f'calldata view helper results rejections passed: {output}')


if __name__ == '__main__':
    main()
