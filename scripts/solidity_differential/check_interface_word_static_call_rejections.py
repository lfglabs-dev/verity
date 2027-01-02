"""Located near-miss rejections and positive controls for typed-interface word staticcalls.

Covers static word arguments, `bool`/`bytes32` returns and short-circuit /
`require`-condition placement. Each case is imported on its own. A positive
control must elaborate and leave an olean; a near miss must fail with the exact
`Fixture.sol:line:column` position of the named node, its construct and message,
and leave no olean.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from .check_interface_static_call_rejections import location

WORD = ('interface IWord {\n'
        '    function allowed(address account) external view returns (bool);\n'
        '    function quote(uint256 amount, bytes32 tag) external view returns (uint256);\n'
        '    function tagOf(address account, bool flag) external view returns (bytes32);\n'
        '}\n')
ERROR = 'error Gated();'
# Enum-typed parameters (#2719): the selector encodes `Mode` as `uint8`.
ENUM = ('interface IWord {\n'
        '    enum Mode { A, B, C }\n'
        '    struct Pair { Mode mode; uint256 value; }\n'
        '    function f(Mode mode) external view returns (uint256);\n'
        '    function g(uint256 amount, Mode mode) external returns (bytes32);\n'
        '    function h(address to, Mode mode) external;\n'
        '    function pair(Mode mode) external view returns (uint256, uint256);\n'
        '    function modes(Mode[] calldata list) external view returns (uint256);\n'
        '    function packed(Pair calldata p) external view returns (uint256);\n'
        '}\n')
ENUM_CAST = 'fallible enum conversion in ABI encoding argument is unsupported'
MESSAGES = {
    'parameters': 'typed interface staticcall parameters must be address, uint256, bytes32 or bool',
    'return': 'typed interface staticcall must return exactly one uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address',
    'named': 'named call arguments are outside this slice',
    'effects': 'typed interface staticcall arguments must lower without side effects',
    'encoding': 'effectful ABI encoding argument is unsupported',
    'non-view': 'typed interface calls to non-view functions are outside this slice',
    'external': 'external contract calls are outside this slice',
    'coder-v1-word': 'typed interface call returns other than uint256, int256 and bytes32 are '
                     'unsupported under ABI coder v1: legacy code cleans the word instead of reverting',
}
V1 = 'pragma abicoder v1;\n'


def single(signature, returns='uint256'):
    return f'interface IWord {{\n    function f({signature}) external view returns ({returns});\n}}\n'


# name, declarations, contract members, body, expected
# expected: None (positive control) or (marker, occurrence, construct, message key or literal)
CASES = [
    ('address-argument', WORD, '', 'bool b = IWord(oracle).allowed(msg.sender); return b ? 1 : 0;', None),
    ('word-arguments', WORD, '', 'uint256 v = IWord(oracle).quote(x, bytes32(x)); return v;', None),
    ('literal-argument', WORD, '', 'uint256 v = IWord(oracle).quote(7, bytes32(0)); return v;', None),
    ('bool-argument', WORD, '',
     'bytes32 t = IWord(oracle).tagOf(oracle, x > 1); return uint256(t);', None),
    ('or-operand', WORD, '',
     'bool b = oracle == address(0) || IWord(oracle).allowed(msg.sender); return b ? 1 : 0;', None),
    ('and-operands', WORD, '',
     'bool b = IWord(oracle).allowed(msg.sender) && IWord(oracle).allowed(oracle); return b ? 1 : 0;',
     None),
    ('require-condition', WORD, ERROR,
     'require(oracle == address(0) || IWord(oracle).allowed(msg.sender), Gated()); return x;', None),
    ('require-string', WORD, '',
     'require(IWord(oracle).allowed(msg.sender), "gated"); return x;', None),
    # Narrow, payable and fixed-bytes parameters, `address` returns, converted arguments
    # and any expression position, in every contract (#2830).
    ('narrow-parameter', single('uint128 amount'), '',
     'uint256 v = IWord(oracle).f(1); return v;', None),
    ('payable-parameter', single('address payable account'), '',
     'uint256 v = IWord(oracle).f(payable(oracle)); return v;', None),
    ('bytes-parameter', single('bytes calldata data'), '',
     'uint256 v = IWord(oracle).f(""); return v;',
     ('IWord(oracle).f("")', 0, 'FunctionCall', 'parameters')),
    ('bytes4-parameter', single('bytes4 tag'), '',
     'uint256 v = IWord(oracle).f(bytes4(0)); return v;', None),
    ('address-return', single('uint256 amount', 'address'), '',
     'address a = IWord(oracle).f(x); return uint256(uint160(a));', None),
    ('narrow-argument', WORD, '',
     'uint8 small = uint8(x); uint256 v = IWord(oracle).quote(small, bytes32(0)); return v;', None),
    # A bounds-checked read is an argument with a prelude on the word path.
    ('indexed-argument', single('uint256 amount'), 'uint256[] a;',
     'uint256 v = IWord(oracle).f(a[x]); return v;',
     ('a[x]', 0, 'IndexAccess', 'effects')),
    # A checked expression is evaluated at its argument position, before the call.
    ('checked-argument', WORD, '',
     'uint256 v = IWord(oracle).quote(x + 1, bytes32(0)); return v;', None),
    # Declaration-order and commuting reordered scalars share positional lowering.
    ('named-arguments', WORD, '',
     'bool b = IWord(oracle).allowed({account: oracle}); return b ? 1 : 0;', None),
    ('named-arguments-declared-order', WORD, '',
     'uint256 v = IWord(oracle).quote({amount: x, tag: bytes32(x)}); return v;', None),
    ('named-arguments-reordered', WORD, '',
     'uint256 v = IWord(oracle).quote({tag: bytes32(x), amount: x}); return v;', None),
    ('named-statement-competing-panics', WORD, '',
     'IWord(oracle).quote({tag: bytes32(1 / x), amount: x - 1}); return x;',
     ('IWord(oracle).quote', 0, 'FunctionCall', 'named')),
    ('nested-argument', WORD, '',
     'uint256 v = IWord(oracle).quote(IWord(oracle).quote(1, bytes32(0)), bytes32(0)); return v;',
     None),
    # A nested call that is not `view` commits state (#3265).
    ('nested-nonview-argument', WORD + 'interface INext { function next() external returns (uint256); }\n',
     '', 'uint256 v = IWord(oracle).quote(INext(oracle).next(), bytes32(0)); return v;',
     ('INext(oracle).next()', 0, 'FunctionCall', 'encoding')),
    ('not-operand', WORD, ERROR,
     'require(!IWord(oracle).allowed(msg.sender), Gated()); return x;', None),
    ('equality-operand', WORD, ERROR,
     'require(IWord(oracle).quote(1, bytes32(0)) == 5, Gated()); return x;', None),
    ('conditional-operand', WORD, '',
     'bool b = x > 1 ? IWord(oracle).allowed(oracle) : false; return b ? 1 : 0;', None),
    ('if-condition', WORD, '',
     'if (IWord(oracle).allowed(oracle)) { return 1; } return 0;', None),
    # A helper call is evaluated before the revert data is encoded.
    ('error-argument', WORD, 'error Coded(uint256 code);',
     'require(x > 1, Coded(IWord(oracle).quote(1, bytes32(0)))); return x;', None),
    # An `enum` conversion as a whole argument converts at its position and panics with
    # 0x21 out of range (#2719, #2831): single-return view, multi-return view (admitted
    # by #3083 via `externalArgs := true` in `lowerInterfaceMultiStaticCall`), non-view
    # with a result, and void.
    ('enum-cast-view-argument', ENUM, '',
     'uint256 v = IWord(oracle).f(IWord.Mode(x)); return v;', None),
    ('enum-cast-parenthesized-argument', ENUM, '',
     'uint256 v = IWord(oracle).f((IWord.Mode(uint8(x)))); return v;', None),
    ('enum-cast-multi-return-argument', ENUM, '',
     '(uint256 a, uint256 b) = IWord(oracle).pair(IWord.Mode(x)); return a + b;', None),
    ('enum-cast-result-argument', ENUM, 'uint256 s;',
     's = x; bytes32 w = IWord(oracle).g(x + 1, IWord.Mode(x)); return uint256(w);', None),
    ('enum-cast-void-argument', ENUM, 'uint256 s;',
     's = x; IWord(oracle).h(oracle, IWord.Mode(x % 4)); return x;', None),
    # The identity conversion `E(e)` of an `E` value cannot fail and stays admitted.
    ('enum-identity-view-argument', ENUM, '',
     'IWord.Mode m = IWord.Mode(x); uint256 v = IWord(oracle).f(IWord.Mode(m)); return v;', None),
    ('enum-identity-void-argument', ENUM, 'uint256 s;',
     's = x; IWord.Mode m = IWord.Mode(x); IWord(oracle).h(oracle, IWord.Mode(m)); return x;', None),
    # Anywhere else in an argument a conversion stays rejected.
    ('enum-cast-in-conditional-argument', ENUM, '',
     'uint256 v = IWord(oracle).f(x > 1 ? IWord.Mode(x) : IWord.Mode.A); return v;',
     ('IWord.Mode(x)', 0, 'FunctionCall', ENUM_CAST)),
    ('enum-cast-in-abi-encode', ENUM, '',
     'return uint256(keccak256(abi.encode(IWord.Mode(x))));',
     ('IWord.Mode(x)', 0, 'FunctionCall', ENUM_CAST)),
    ('enum-array-argument', ENUM, '',
     'IWord.Mode[] memory list = new IWord.Mode[](1); uint256 v = IWord(oracle).modes(list); return v;',
     ('IWord.Mode[] memory list', 0, 'VariableDeclaration',
      'unsupported dynamic memory array local type enum IWord.Mode[]')),
    ('enum-struct-argument', ENUM, '',
     'IWord.Pair memory p = IWord.Pair(IWord.Mode.B, x); uint256 v = IWord(oracle).packed(p); return v;',
     ('IWord(oracle).packed(p)', 0, 'FunctionCall', 'parameters')),
    ('storage-enum-argument', ENUM, 'IWord.Mode m;',
     'uint256 v = IWord(oracle).f(m); return v;',
     ('m)', 0, 'Identifier', 'unsupported scalar storage type t_enum(Mode)')),
    # A `nonpayable` callee in this stateless contract takes the CALL route since #2842
    # (`check_nonview_typed_call.py --case stateless`, `statelessFlag`).
    ('non-view-call', 'interface IWord {\n    function f(address a) external returns (bool);\n}\n', '',
     'bool b = IWord(oracle).f(oracle); return b ? 1 : 0;', None),
    # Under `pragma abicoder v1` legacy cleans a `bool`, `address` or narrow return word instead
    # of reverting (#3095): the word, converted-argument and dynamic-argument paths all reject
    # it at the callee, while `uint256` and `bytes32` returns keep every path.
    ('coder-v1-bool-address-argument', V1 + WORD, '',
     'bool b = IWord(oracle).allowed(msg.sender); return b ? 1 : 0;',
     ('IWord(oracle).allowed', 0, 'MemberAccess', 'coder-v1-word')),
    ('coder-v1-bool-require-condition', V1 + WORD, ERROR,
     'require(oracle == address(0) || IWord(oracle).allowed(msg.sender), Gated()); return x;',
     ('IWord(oracle).allowed', 0, 'MemberAccess', 'coder-v1-word')),
    ('coder-v1-address-checked-argument', V1 + single('uint256 amount', 'address'), '',
     'address a = IWord(oracle).f(x + 1); return uint256(uint160(a));',
     ('IWord(oracle).f', 0, 'MemberAccess', 'coder-v1-word')),
    ('coder-v1-uint16-bytes-argument', V1 + single('bytes calldata data', 'uint16'), 'uint256 s;',
     's = x; return IWord(oracle).f("");',
     ('IWord(oracle).f', 0, 'MemberAccess', 'coder-v1-word')),
    ('coder-v1-word-arguments', V1 + WORD, '',
     'uint256 v = IWord(oracle).quote(x + 1, bytes32(x)); return v;', None),
    ('coder-v1-bytes32-bool-argument', V1 + WORD, '',
     'bytes32 t = IWord(oracle).tagOf(oracle, x > 1); return uint256(t);', None),
    ('coder-v1-uint256-bytes-argument', V1 + single('bytes calldata data'), 'uint256 s;',
     's = x; return IWord(oracle).f("");', None),
    ('value-option', 'interface IWord {\n    function f(address a) external payable returns (bool);\n}\n', '',
     'bool b = IWord(oracle).f{value: 1}(oracle); return b ? 1 : 0;',
     ('IWord(oracle).f{value: 1}', 0, 'FunctionCallOptions', 'external')),
]


def source(declarations, members, body):
    return (f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n{declarations}\n'
            f'contract C {{\n    {members}\n'
            f'    function checked(address oracle, uint256 x) external returns (uint256) {{\n'
            f'        {body}\n    }}\n}}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='interface-word-static-call-rejections-',
                                    dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, declarations, members, body, expected in CASES:
        if args.only and args.only not in name:
            continue
        directory = output / name
        directory.mkdir()
        text = source(declarations, members, body)
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function checked(address,uint256)
''')
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True, timeout=300)
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise SystemExit(f'{name}: positive control failed\n{log}')
            diagnostic = None
        else:
            marker, occurrence, construct, key = expected
            line, column = location(text, marker, occurrence)
            diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                          f'[solidity-import:unsupported] {MESSAGES.get(key, key)}')
            if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass interface-word-static-call-{name}', flush=True)
    print(f'interface word staticcall rejections passed: {output}')


if __name__ == '__main__':
    main()
