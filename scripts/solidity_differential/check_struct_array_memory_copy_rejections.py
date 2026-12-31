"""Located rejections around `S[] calldata` arguments of `S[] memory` parameters.

Also of `S[] calldata` values assigned to `S[] memory` variables. Every case is a neighbour of a
shape `check_struct_array_memory_copy` or `check_struct_array_memory_assign` accepts, checked on
both pipelines (`viaIR` on and off) where the compiler release has both.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

from .engine import WORKSPACE, HarnessError, write_json

ITEM = 'struct Item { uint256 a; bytes data; }'
FLAT = 'struct Flat { uint256 a; uint256 b; }'
LENGTH = 'private pure returns (uint256) { return x.length; }'

# name, declarations before the contract, contract body, root signature, diagnostic
CASES = [
    ('memory-parameter-to-memory-parameter', '', f'''
    {ITEM}
    function _n(Item[] memory x) {LENGTH}
    function entry(Item[] memory x) external pure returns (uint256) {{ return _n(x); }}''',
     '«Item[]»', 'memory struct arrays require a struct whose members are unsigned scalars, '
     'address, bool or bytes32'),
    ('converted-parameter-forwarded', '', f'''
    {ITEM}
    function _n(Item[] memory x) {LENGTH}
    function _via(Item[] memory x) private pure returns (uint256) {{ return _n(x); }}
    function entry(Item[] calldata x) external pure returns (uint256) {{ return _via(x); }}''',
     '«Item[]»', 'memory struct arrays require a struct whose members are unsigned scalars, '
     'address, bool or bytes32'),
    ('reassigned-parameter', '', f'''
    {ITEM}
    function _n(Item[] memory x, Item[] memory y) private pure returns (uint256) {{
        x = y;
        return x.length;
    }}
    function entry(Item[] calldata x, Item[] calldata y) external pure returns (uint256) {{
        return _n(x, y);
    }}''',
     '«Item[]», «Item[]»', 'reassigned memory struct array parameter whose struct has string or '
     'bytes members is outside this slice'),
    ('element-member-write', '', f'''
    {ITEM}
    function _n(Item[] memory x) private pure returns (uint256) {{ x[0].a = 1; return x[0].a; }}
    function entry(Item[] calldata x) external pure returns (uint256) {{ return _n(x); }}''',
     '«Item[]»', 'expected a struct-array element'),
    ('member-to-calldata-parameter', '', f'''
    {FLAT}
    struct Bundle {{ Flat[] flats; }}
    function _n(Flat[] calldata x) {LENGTH}
    function entry(Bundle calldata b) external pure returns (uint256) {{ return _n(b.flats); }}''',
     'Bundle', 'a struct array member of a calldata struct passed to a calldata parameter is '
     'outside this slice'),
    ('nested-struct-member', '', f'''
    {FLAT}
    struct Nested {{ uint256 a; Flat f; }}
    function _n(Nested[] memory x) {LENGTH}
    function entry(Nested[] calldata x) external pure returns (uint256) {{ return _n(x); }}''',
     '«Nested[]»', 'ABI schema: expected an unsigned scalar type'),
    ('inner-array-member', '', f'''
    struct Inner {{ uint256 a; uint256[] xs; }}
    function _n(Inner[] memory x) {LENGTH}
    function entry(Inner[] calldata x) external pure returns (uint256) {{ return _n(x); }}''',
     '«Inner[]»', 'ABI schema: expected an unsigned scalar type'),
    ('user-defined-value-member', 'type Tick is int24;', f'''
    struct Ticked {{ uint256 a; Tick t; }}
    function _n(Ticked[] memory x) {LENGTH}
    function entry(Ticked[] calldata x) external pure returns (uint256) {{ return _n(x); }}''',
     '«Ticked[]»', 'memory struct arrays require a struct whose members are unsigned scalars, '
     'address, bool or bytes32'),
    ('calldata-slice', '', f'''
    {FLAT}
    function _n(Flat[] memory x) {LENGTH}
    function entry(Flat[] calldata x) external pure returns (uint256) {{ return _n(x[1:]); }}''',
     '«Flat[]»', 'unsupported reference IndexRangeAccess'),
    ('conditional-argument', '', f'''
    {ITEM}
    function _n(Item[] memory x) {LENGTH}
    function entry(Item[] calldata x, Item[] calldata y, bool c) external pure returns (uint256) {{
        return _n(c ? x : y);
    }}''',
     '«Item[]», «Item[]», bool', 'unsupported reference Conditional'),
    ('external-library-argument',
     f'library Counter {{ {ITEM} function count(Item[] memory x) external pure returns (uint256) '
     '{ return x.length; } }', '''
    function entry(Counter.Item[] calldata x) external pure returns (uint256) {
        return Counter.count(x);
    }''',
     '«Counter.Item[]»', 'external library calls are outside this slice'),
    ('copied-element-read', '', f'''
    {ITEM}
    function entry(Item[] calldata x) external pure returns (uint256) {{
        Item[] memory m = x;
        return m[0].a;
    }}''',
     '«Item[]»', 'an element of a memory struct array whose struct has string or bytes members is '
     'outside this slice (only whole-element assignment from storage)'),
    ('slice-initializer', '', f'''
    {FLAT}
    function entry(Flat[] calldata x) external pure returns (uint256) {{
        Flat[] memory m = x[1:];
        return m.length;
    }}''',
     '«Flat[]»', 'unsupported reference IndexRangeAccess'),
    ('tuple-initializer', '', f'''
    {FLAT}
    function entry(Flat[] calldata x, uint256 n) external pure returns (uint256) {{
        (Flat[] memory m, uint256 k) = (x, n);
        return m.length + k;
    }}''',
     '«Flat[]», uint256', 'storage or memory path used as a value'),
    ('tuple-result', '', f'''
    {FLAT}
    function entry(Flat[] calldata x) external pure returns (Flat[] memory, uint256) {{
        return (x, 1);
    }}''',
     '«Flat[]»', 'storage or memory path used as a value'),
    ('returned-signed-beside-bytes-member', '', f'''
    struct Mixed {{ int32 a; bytes data; }}
    function entry(Mixed[] calldata x) external pure returns (Mixed[] memory) {{ return x; }}''',
     '«Mixed[]»', 'storage or memory path used as a value'),
]


def run_case(base_dir, via_ir, case):
    name, before, body, params, expected = case
    label = name + ('' if via_ir else '-legacy')
    case_dir = base_dir / label
    case_dir.mkdir(parents=True, exist_ok=True)
    (case_dir / 'Fixture.sol').write_text(
        '// SPDX-License-Identifier: MIT\npragma solidity ^0.8.30;\n'
        f'{before}\ncontract RejectFixture {{{body}\n}}\n')
    driver = case_dir / 'Reject.lean'
    driver.write_text(f'''import Compiler.SolidityImport.Import

solidity_import rejected from "{case_dir}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {str(via_ir).lower()}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract RejectFixture
  function entry({params})
''')
    proc = subprocess.run(['lake', 'env', 'lean', str(driver)], cwd=WORKSPACE, text=True,
                          capture_output=True, timeout=300)
    combined = proc.stdout + '\n' + proc.stderr
    (case_dir / 'lean.log').write_text(combined)
    if proc.returncode == 0:
        raise HarnessError(f'rejection case {label} unexpectedly elaborated cleanly')
    located = [line for line in combined.splitlines()
               if 'Fixture.sol:' in line and expected in line]
    if not located:
        raise HarnessError(f'rejection case {label} failed with an unexpected or unlocated '
                           f'diagnostic:\nexpected: {expected}\nactual:\n{combined}')
    return {'case': label, 'expected': expected, 'passed': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', help='run only the named rejection case')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(
        prefix='struct-array-memory-copy-rejections-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [case for case in CASES if not args.only or case[0] == args.only]
    if not selected:
        raise HarnessError(f'unknown rejection case {args.only}')
    results = []
    for case in selected:
        for via_ir in (True, False):
            results.append(run_case(output, via_ir, case))
            print(f'pass rejection {results[-1]["case"]}', flush=True)
    write_json(output / 'summary.json', {'passed': True, 'cases': results})
    print(f'all {len(results)} struct array memory copy rejection controls passed: {output}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
