"""Positive controls and located rejections at the admission boundary of terminal inline-assembly
roots (`lowerTerminalAssemblyRoot?`).

Each case is one root whose body is one assembly block, imported on its own, via-IR and legacy. A
positive control must elaborate and leave an olean; a rejection must fail with the exact
`Fixture.sol:line:column` position, its construct and message, and leave no olean. The cases sit
one step to each side of a bound: the last word below `0x1000` and the first beyond it, offsets
whose word arithmetic wraps, an offset reassigned after its declaration, and sixteen or seventeen
nested helper frames (`Denote.defaultInternalCallFuel` is 16; one more frame would revert in the
model only). The behaviour of the admitted shapes is `check_yul_terminal_assembly.py`.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HEADER = '// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\n\ncontract C {\n'
CALL = 'YulFunctionCall'
NO_OFFSET_BOUND = 'terminal inline assembly memory offset must have a static bound'
TOP = '0x' + 'ff' * 32
SECOND_BYTE = '0x00ff' + '00' * 30


def root(*lines):
    """A root `f(uint256 x)` whose body is one assembly block of `lines` returning word 0."""
    body = ''.join(f'            {line}\n' for line in (*lines, 'return(0x00, 0x20)'))
    return ('    function f(uint256 x) external pure returns (uint256) {\n        assembly {\n'
            + body + '        }\n    }\n')


def chain(depth):
    """`depth` nested helper frames: `link1` calls `link2`, down to `link{depth}`. The store
    at 0x80 takes the block past the scratch words, so the helpers are outlined, not inlined."""
    links = [f'function link{i}(w) -> r {{ r := link{i + 1}(add(w, {i})) }}'
             for i in range(1, depth)]
    return root(*links, f'function link{depth}(w) -> r {{ r := mul(w, 3) }}', 'mstore(0x80, link1(x))')


# name, contract body, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('last-word', root('mstore(0x0fe0, x)'), None),
    ('beyond-memory-end', root('mstore(0x1000, x)'),
     ('mstore(0x1000', CALL,
      'terminal inline assembly memory range may reach 4128, beyond 4096')),
    # The index wraps to 1, so the byte read is 0xff: the store ends at 0x0fe0 + 0xff + 0x20.
    ('wrapping-add', root(f'mstore(add(0x0fe0, byte(add({TOP}, 2), {SECOND_BYTE})), x)'),
     ('mstore(add', CALL, 'terminal inline assembly memory range may reach 4351, beyond 4096')),
    ('bounded-sub', root('mstore(sub(0x40, and(x, 0x20)), x)'), None),
    ('wrapping-sub', root('mstore(sub(and(x, 0x20), 0x20), x)'),
     ('mstore(sub', CALL, NO_OFFSET_BOUND)),
    ('declared-offset', root('let p := add(0x40, and(x, 0x20))', 'mstore(p, x)'), None),
    ('reassigned-offset', root('let p := 0x40', 'p := add(p, x)', 'mstore(p, x)'),
     ('mstore(p', CALL, NO_OFFSET_BOUND)),
    ('sixteen-frames', chain(16), None),
    ('seventeen-frames', chain(17),
     ('function link17', 'YulFunctionDefinition',
      'Yul function link17 is nested more than 16 calls deep')),
]
PROFILES = {
    'via-ir': 'using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }',
    'legacy': 'using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }',
}


def location(text, marker):
    start = text.index(marker)
    line_start = text.rfind('\n', 0, start) + 1
    return text.count('\n', 0, start) + 1, start - line_start + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.only and args.only not in {case[0] for case in CASES}:
        parser.error(f'unknown case {args.only}')
    workspace = Path.cwd()
    output = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(
        prefix='yul-terminal-assembly-rejections-', dir=workspace / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, body, expected in CASES:
        if args.only and args.only != name:
            continue
        text = HEADER + body + '}\n'
        for pipeline, profile in PROFILES.items():
            directory = output / f'{name}-{pipeline}'
            directory.mkdir()
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  {profile}
  contract C
  function f(uint256)
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=workspace, text=True, capture_output=True, timeout=600)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            diagnostic = None
            if expected is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{name}: positive control failed ({pipeline})\n{log}')
            else:
                marker, construct, message = expected
                line, column = location(text, marker)
                diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                              f'[solidity-import:unsupported] {message}\n')
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r} '
                                     f'({pipeline})\n{log}')
            results.append({'case': name, 'pipeline': pipeline, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass yul-terminal-assembly-rejections-{name}-{pipeline}', flush=True)
    print(f'terminal inline-assembly rejections passed: {output}')


if __name__ == '__main__':
    main()
