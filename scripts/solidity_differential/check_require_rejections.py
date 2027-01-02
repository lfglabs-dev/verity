"""Actual importer near-miss checks with precise source locations and no olean."""
from pathlib import Path
import re
import subprocess
import tempfile
from cases import generate


def main():
    boolean_cases = generate({'variables': {'flag': 1}}, 256, 2451, [])
    if {values['flag'] for _, values in boolean_cases} != {0, 1}:
        raise RuntimeError('one-bit generated variables must cover exactly canonical booleans')
    root = Path(__file__).resolve().parents[2]
    output = Path(tempfile.mkdtemp(prefix='require-rejections-', dir=root / '.lake'))
    failures = []
    cases = [
        ('literal', 'require(value > 7, "message");', None),
        # Imports since 8312a1b23 (#2851): the condition, then an empty revert, as solc. A/B/C
        # value checks: storage-packed-signed-int (`fail()` reverts through a bare require) and
        # storage-signed-narrow-values (`require(x != 20)` on the reverting and passing paths).
        # A user-defined `require` still reaches the builtin-signature guard:
        # check_storage_rejections' require-user-defined-rejected (#2831).
        ('no-message', 'require(value > 7);', None),
        ('custom-error', 'require(value > 7, Failure(value));', None),
        # Checked custom-error arguments import since 0eedfbe15 (#2941). A/B/C on this exact
        # fixture, solc 0.8.34 legacy and via-IR: both pipelines evaluate `value + 1` whatever the
        # condition is, so 2^256-1 (condition true) reverts with Panic(0x11), as the model does; the
        # failing side encodes Failure(value + 1). Moving the same argument next to a `bytes`
        # parameter still rejects (the string/bytes require path needs effect-free scalars).
        ('custom-error-expression-accepted', 'require(value > 7, Failure(value + 1));', None),
        ('custom-error-expression-dynamic-sibling-rejected',
         'require(value > 7, Failure(value + 1, "x"));',
         'require with a string or bytes custom error needs variable or literal string and bytes arguments and effect-free scalar arguments'),
        # Named arguments in declaration order lower as the positional call.
        ('custom-error-named', 'require(value > 7, Failure({value: value}));', None),
        ('custom-error-named-reordered', 'require(value > 7, Failure({code: 1, value: value}));',
         'named custom-error arguments'),
        # int8..int256 custom-error parameters import since 3981f71ea (#2918). A/B/C on this exact
        # fixture and on `require(value < 2**255, ...)` (negative int256 arguments in the revert
        # data), legacy and via-IR, agree. The same conversion next to a `bytes` parameter
        # still rejects.
        ('custom-error-signed-accepted', 'require(value > 7, Failure(int256(value)));', None),
        ('custom-error-signed-dynamic-sibling-rejected',
         'require(value > 7, Failure(int256(value), "x"));',
         'require with a string or bytes custom error needs variable or literal string and bytes arguments and effect-free scalar arguments'),
        # `bytes` custom-error parameters import since 8bfcd7b1e; in a require, a `bytes`
        # argument must be a variable or a literal, and `bytes("x")` is a conversion call.
        ('custom-error-dynamic', 'require(value > 7, Failure(bytes("x")));',
         'require with a string or bytes custom error needs variable or literal string and bytes arguments and effect-free scalar arguments'),
        ('dynamic-message', 'require(value > 7, reason);', None),
        ('byte-string-cast', 'require(value > 7, string(hex"61"));', None),
        ('abi-decode', 'abi.decode(abi.encode(value), (uint256));', 'abi.decode is outside this slice'),
        ('other-call', 'helper(value);', None),
        # assert(c) imports since 3c28a3154 (#2880): Panic(0x01) when c is false; the
        # assert-statement A/B/C check (AssertStatementSequence) checks the values. A discarded
        # builtin call other than require/assert still reaches the expression-statement guard (#2831).
        ('assert-call', 'assert(value > 7);', None),
        ('discarded-builtin-call', 'keccak256(abi.encode(value));', 'only builtin require calls'),
    ]
    for name, statement, expected in cases:
        directory = output / name
        directory.mkdir()
        source = '''pragma solidity 0.8.34;
contract C {
 error Failure(uint256 value);
 function helper(uint256 value) internal pure returns (uint256) { return value; }
 function checked(uint256 value, string memory reason) external pure returns (uint256) {
  ''' + statement + '''
  return value;
 }
}
'''
        source = source.replace(', string memory reason', '')
        if name == 'abi-decode':
            source = source.replace('abi.decode(abi.encode(value), (uint256));',
                                    'return abi.decode(abi.encode(value), (uint256));')
            source = source.replace('  return value;\n', '')
        if name.startswith('custom-error-signed'):
            source = source.replace('error Failure(uint256 value)', 'error Failure(int256 value)')
        if name.endswith('-dynamic-sibling-rejected'):
            source = re.sub(r'error Failure\((u?int256) value\)', r'error Failure(\1 value, bytes data)', source)
        if name == 'custom-error-named-reordered':
            source = source.replace('error Failure(uint256 value)', 'error Failure(uint256 value, uint256 code)')
        if name == 'custom-error-dynamic':
            source = source.replace('error Failure(uint256 value)', 'error Failure(bytes value)')
        (directory / 'Fixture.sol').write_text(source)
        # Dynamic parameters themselves are unsupported; use a local string
        # expression so the rejection is pinned specifically to require lowering.
        if name == 'dynamic-message':
            source = (directory / 'Fixture.sol').read_text().replace(', string memory reason', '')
            source = source.replace('require(value > 7, reason);', 'require(value > 7, string.concat("a", "b"));')
            (directory / 'Fixture.sol').write_text(source)
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function checked(uint256)
''')
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True)
        text = result.stdout + result.stderr
        (directory / 'check.log').write_text(text)
        if expected is None:
            if result.returncode or not artifact.exists():
                failures.append(f'{name}: positive control failed\n{text}')
                print(f'FAIL require-{name}', flush=True)
                continue
        elif (result.returncode == 0 or artifact.exists() or expected not in text or
              not re.search(r'Fixture\.sol:\d+:\d+:', text)):
            failures.append(f'{name}: expected located importer rejection {expected!r}\n{text}')
            print(f'FAIL require-{name}', flush=True)
            continue
        print(f'pass require-{name}', flush=True)
    # Every case runs; one failure must not hide the others (#2831).
    if failures:
        raise RuntimeError(f'{len(failures)} require rejection cases failed:\n\n' + '\n\n'.join(failures))


if __name__ == '__main__':
    main()
