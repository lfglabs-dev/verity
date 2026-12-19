"""Positive control and located rejections for non-bumping Yul scratch `calldatacopy`."""
import argparse, json, re, subprocess, tempfile
from pathlib import Path

ML = "Yul scratch calldatacopy length must match the copied calldata parameter's .length"
MS = "Yul scratch calldatacopy source must be a validated bytes or string calldata parameter's .offset"
MD = 'Yul scratch keccak256 dynamic slice at offset '
MC = 'Yul scratch keccak256 length must be a compile-time constant'
MF = 'Yul reads of the free-memory pointer may only restore it or place a bubbled revert'
CASES = [
    ('positive', 'calldatacopy(p, a.offset, a.length) h := keccak256(p, a.length)', True, None),
    ('mismatch-copy-len', 'calldatacopy(p, a.offset, b.length) h := keccak256(p, a.length)', True, ML),
    ('mismatch-keccak-len', 'calldatacopy(p, a.offset, a.length) h := keccak256(p, b.length)', True, MD + '0'),
    ('mismatch-keccak-off', 'calldatacopy(p, a.offset, a.length) h := keccak256(add(p, 1), a.length)', True, MD + '1'),
    ('uncopied-keccak', 'h := keccak256(p, a.length)', True, MD + '0'),
    ('len-plus-one', 'calldatacopy(p, a.offset, a.length) h := keccak256(p, add(a.length, 1))', True, MC),
    ('fixed-after-dyn', 'calldatacopy(p, a.offset, a.length) h := keccak256(p, 32)', True, 'reads unwritten bytes'),
    ('dyn-revert-len', 'calldatacopy(p, a.offset, a.length) revert(p, a.length)', True, 'Yul scratch revert length must be a compile-time constant'),
    ('fixed-revert-after-dyn', 'calldatacopy(p, a.offset, a.length) mstore8(p, 1) revert(p, 32)', True, 'Yul scratch revert range [0, 32) reads unwritten bytes'),
    ('overlap-unwritten-64', 'mstore(add(p, 32), 1) calldatacopy(add(p, 31), a.offset, a.length) mstore(add(p, 1), keccak256(add(p, 31), a.length)) h := keccak256(add(p, 1), 64)', True, 'range [1, 65) reads unwritten bytes'),
    ('offset-over-bound', 'calldatacopy(add(p, 4097), a.offset, a.length) h := keccak256(add(p, 4097), a.length)', True, 'offset 4097 exceeds static bound 4096'),
    ('dyn-dst-off', 'calldatacopy(add(p, n), a.offset, a.length) h := keccak256(p, a.length)', True, 'must be a compile-time constant'),
    ('selector-src', 'calldatacopy(p, 0, a.length) h := keccak256(p, a.length)', True, MS),
    ('calldatasize-src', 'calldatacopy(p, calldatasize(), 32) h := keccak256(p, 32)', True, MS),
    ('ptr-as-src', 'calldatacopy(p, p, a.length) h := keccak256(p, a.length)', True, MS),
    ('const-len', 'calldatacopy(p, a.offset, 32) h := keccak256(p, 32)', True, ML),
    ('mutable-yul-len', 'let l := a.length calldatacopy(p, a.offset, l) h := keccak256(p, l)', True, ML),
    ('if-branch-only', 'if t { calldatacopy(p, a.offset, a.length) } h := keccak256(p, a.length)', True, MD + '0'),
    ('for-body-only', 'for { let i := 0 } lt(i, 2) { i := add(i, 1) } { calldatacopy(p, a.offset, a.length) } h := keccak256(p, a.length)', True, MD + '0'),
    ('switch-arms-only', 'switch n case 0 { calldatacopy(p, a.offset, a.length) } default { calldatacopy(p, a.offset, a.length) } h := keccak256(p, a.length)', True, MD + '0'),
    ('dirty-fmp', 'mstore(0x21, 1) calldatacopy(p, a.offset, a.length) h := keccak256(p, a.length)', True, 'cannot use a dirtied free-memory pointer'),
    ('raw-fmp-return', 'calldatacopy(p, a.offset, a.length) h := keccak256(p, a.length) n := mload(64)', True, 'cannot be combined with high-level memory buffers'),
    ('mload-after-copy', 'mstore(add(p, 32), 1) calldatacopy(add(p, 31), a.offset, a.length) h := keccak256(add(p, 31), a.length) n := mload(add(p, 33))', True, 'unsupported Yul builtin mload'),
    ('no-keccak', 'calldatacopy(p, a.offset, a.length)', True, MF),
    ('calldata-reassign', 'a = b; assembly { let p := mload(64) calldatacopy(p, a.offset, a.length) h := keccak256(p, a.length) }', False, 'unsupported'),
    ('calldata-off-assign', 'a.offset := 4 calldatacopy(p, a.offset, a.length) h := keccak256(p, a.length)', True, 'non-scalar reference'),
    ('calldata-slice', 'bytes calldata s = a[1:]; assembly { let p := mload(64) calldatacopy(p, s.offset, s.length) h := keccak256(p, s.length) }', False, MS),
    ('calldata-view', 'function _v() private pure returns (uint256 k, bytes calldata v) { assembly { k := 1 v.offset := 4 v.length := 32 } } function f(bytes calldata, bytes calldata, bool, uint256) external pure returns (bytes32 h) { (uint256 k, bytes calldata v) = _v(); assembly { let p := mload(64) calldatacopy(p, v.offset, v.length) h := xor(k, keccak256(p, v.length)) } }', None, MS),
]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--only'); ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    out = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='yul-scd-rej-', dir=Path.cwd() / '.lake'))
    out.mkdir(parents=True, exist_ok=True)
    res = []
    for name, body, is_asm, msg in CASES:
        if args.only and args.only != name: continue
        d = out / name; d.mkdir(exist_ok=True)
        inner = (f'function f(bytes calldata a, bytes calldata b, bool t, uint256 n) external pure returns (bytes32 h) {{ '
                 + (f'assembly {{ let p := mload(64) {body} }}' if is_asm else body) + ' }') if is_asm is not None else body
        (d / 'Fixture.sol').write_text(f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\ncontract C {{\n{inner}\n}}\n')
        drv, ol = d / 'Check.lean', d / 'Check.olean'
        drv.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import tested from "{d}" entry "Fixture.sol"\n'
                       '  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }\n'
                       '  contract C\n  function f(bytes,bytes,bool,uint256)\n')
        p = subprocess.run(['lake', 'env', 'lean', '-o', str(ol), str(drv)], capture_output=True, text=True, timeout=180)
        log = p.stdout + p.stderr
        if msg is None and (p.returncode or not ol.exists()): raise SystemExit(f'{name}: positive control failed:\n{log}')
        if msg is not None and (p.returncode == 0 or ol.exists() or msg not in log or not re.search(r'Fixture\.sol:\d+:\d+:', log)):
            raise SystemExit(f'{name}: expected {msg!r}, got:\n{log}')
        res.append({'case': name, 'ok': True})
    (out / 'summary.json').write_text(json.dumps({'results': res}, indent=2) + '\n')
    print(f'PASS: {len(res)} yul-scratch-calldatacopy rejection checks ({out})')

if __name__ == '__main__': main()
