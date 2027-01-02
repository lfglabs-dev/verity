"""A/B/C differential and rejection checks for bounded Yul byte-buffer cursor `mload`/`keccak256`."""
import argparse, subprocess, sys, tempfile
from pathlib import Path
from eth_abi import encode
from eth_utils import keccak
from .anvil import SequenceAdapter as EVM
from .check_byte_exact_return import SENDER, rlp_encode_sender
from .denote import SequenceAdapter as Denote
from .engine import HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/YulBytesCursorLoadKeccak.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulBytesCursorLoadKeccakModel.lean')
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "YulBytesCursorLoadKeccak.sol"'
COMMON_ROOTS = ['extractWordsAndHash(bytes,bytes32,uint256,address)',
                'commutedAndChained(bytes,uint256,uint256)',
                'cursorSurvivesReassign(bytes,bytes,uint256)']
VIA_IR_ONLY = 'dirtyAddressFromKeccak(bytes,bytes32,address)'
MSG_ML = 'YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload'
MSG_ML_B, MSG_ML_SS = MSG_ML + ': byte-buffer read range is not proved within the payload', MSG_ML + ': ShortStrings byte buffer'
MSG_KC = 'YulFunctionCall: [solidity-import:unsupported] Yul byte-buffer keccak256'
MSG_KC_B, MSG_KC_SS = MSG_KC + ': slice range is not proved within the payload', MSG_KC + ': ShortStrings byte buffer'
_SS = 'function _s(bytes32 v) internal pure returns (string memory) { string memory s = new string(32); assembly ("memory-safe") { mstore(s, 200) mstore(add(s, 0x20), v) } return s; } '
REJECTIONS = [
    ('cursor-mload-unguarded', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { assembly { let cur := add(b, add(o, 0x20)) r := mload(cur) } }', 'f(bytes,uint256)', MSG_ML_B, True),
    ('cursor-mload-off-by-one', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { require(o + 127 <= b.length); assembly { let cur := add(b, add(o, 0x20)) r := mload(add(cur, 0x60)) } }', 'f(bytes,uint256)', MSG_ML_B, True),
    ('cursor-mload-unchecked-wrap', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { unchecked { require(o + 128 <= b.length); } assembly { let cur := add(b, add(o, 0x20)) r := mload(add(cur, 0x60)) } }', 'f(bytes,uint256)', MSG_ML_B, True),
    ('cursor-mload-short-string', _SS + 'function f(bytes32 v, uint256 o) external pure returns (uint256 r) { bytes memory a = new bytes(32); for (uint256 i = 0; i < 2; i++) { require(o + 32 <= a.length); assembly { let cur := add(a, add(o, 0x20)) r := mload(cur) } a = bytes(_s(v)); } }', 'f(bytes32,uint256)', MSG_ML_SS, True),
    ('cursor-mload-staticcall-ret', 'function f(address t, uint256 o) external view returns (uint256 r) { bytes memory p = hex""; (bool ok, bytes memory d) = t.staticcall(p); require(ok && o + 32 <= d.length); assembly { let cur := add(d, add(o, 0x20)) r := mload(cur) } }', 'f(address,uint256)', 'Yul word load from low-level staticcall return data is outside this slice', True),
    ('cursor-below-header', 'function f(bytes memory b) external pure returns (uint256 r) { require(b.length >= 64); assembly { let cur := add(b, 0x10) r := mload(cur) } }', 'f(bytes)', 'unbound Yul identifier b', True),
    ('cursor-negative-offset', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { require(o + 64 <= b.length); assembly { let cur := add(b, add(o, 0x20)) r := mload(add(cur, sub(0, 0x20))) } }', 'f(bytes,uint256)', MSG_ML_B, True),
    ('cursor-reassigned', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { require(o + 64 <= b.length); assembly { let cur := add(b, add(o, 0x20)) cur := add(cur, 0x20) r := mload(cur) } }', 'f(bytes,uint256)', 'unbound Yul identifier b', True),
    ('cursor-escape-value', 'function f(bytes memory b) external pure returns (uint256 r) { assembly { let cur := add(b, 0x20) r := cur } }', 'f(bytes)', 'Yul byte-buffer cursor cur may only be used in mcopy, mload or keccak256', True),
    ('cursor-two-cursors', 'function f(bytes memory a, bytes memory b) external pure returns (uint256 r) { require(a.length >= 64 && b.length >= 64); assembly { let c1 := add(a, 0x20) let c2 := add(b, 0x20) r := mload(add(c1, c2)) } }', 'f(bytes,bytes)', MSG_ML, True),
    ('keccak-unguarded', 'function f(bytes memory b, uint256 o) external pure returns (bytes32 h) { assembly { let cur := add(b, add(o, 0x20)) h := keccak256(add(cur, 0x40), 0x40) } }', 'f(bytes,uint256)', MSG_KC_B, True),
    ('keccak-off-by-one', 'function f(bytes memory b, uint256 o) external pure returns (bytes32 h) { require(o + 127 <= b.length); assembly { let cur := add(b, add(o, 0x20)) h := keccak256(add(cur, 0x40), 0x40) } }', 'f(bytes,uint256)', MSG_KC_B, True),
    ('keccak-unchecked-wrap', 'function f(bytes memory b, uint256 o) external pure returns (bytes32 h) { unchecked { require(o + 128 <= b.length); } assembly { let cur := add(b, add(o, 0x20)) h := keccak256(add(cur, 0x40), 0x40) } }', 'f(bytes,uint256)', MSG_KC_B, True),
    ('keccak-dynamic-below-header', 'function f(bytes memory b, uint256 o) external pure returns (bytes32 h) { require(o + 32 <= b.length); assembly { h := keccak256(add(b, o), 0x20) } }', 'f(bytes,uint256)', MSG_KC_B, True),
    ('keccak-const-below-header', 'function f(bytes memory b) external pure returns (bytes32 h) { require(b.length >= 64); assembly { h := keccak256(add(b, 0x10), 0x20) } }', 'f(bytes)', 'unbound Yul identifier b', True),
    ('keccak-short-string', _SS + 'function f(bytes32 v, uint256 o) external pure returns (bytes32 h) { bytes memory a = new bytes(32); for (uint256 i = 0; i < 2; i++) { require(o + 32 <= a.length); assembly { let cur := add(a, add(o, 0x20)) h := keccak256(cur, 0x20) } a = bytes(_s(v)); } }', 'f(bytes32,uint256)', MSG_KC_SS, True),
    ('keccak-zero-slot-default', 'function f() external pure returns (bytes memory b, bytes32 h) { assembly { h := keccak256(add(b, 0x20), 0x20) } }', 'f()', MSG_KC_B, True),
    ('keccak-dirty-addr-raw-yul', 'function f(bytes memory b) external pure returns (uint256 x) { require(b.length >= 64); address d; assembly { let cur := add(b, 0x20) d := keccak256(cur, 0x20) x := d } }', 'f(bytes)', 'Yul read of a narrow local assigned a possibly dirty word in Yul is unsupported', True),
    ('keccak-dirty-addr-legacy', 'function f(bytes memory b) external pure returns (address out) { require(b.length >= 64); address d; assembly { let cur := add(b, 0x20) d := keccak256(cur, 0x20) } out = d; }', 'f(bytes)', 'Yul assignment to narrow local d is unsupported', False),
]
_pat = lambda n, s=13: bytes(((i * 37 + s) & 0xff) for i in range(n))
_derived = lambda b, o: '0x' + keccak(b[o + 64:o + 128])[-20:].hex()
_dirty_extract = lambda b, o, m, a: encode(['uint256', 'bytes32', 'uint256', 'address'], [128, o.to_bytes(32, 'big'), m, a]) + encode(['uint256'], [len(b)]) + b + b'\xff' * ((-len(b)) % 32)

def build_calls(caller, via_ir):
    mx, b128, b193, alt = (1 << 256) - 1, _pat(128, 13), _pat(193, 29), '0x' + '11' * 20
    assert int.from_bytes(keccak(b128[64:128]), 'big') >> 160 != 0
    raw = [(COMMON_ROOTS[0], encode(['bytes', 'bytes32', 'uint256', 'address'], [b, o.to_bytes(32, 'big'), m, exp]))
           for b, o, m, exp in [(b128, 0, 0, _derived(b128, 0)), (b128, 0, 0, alt), (b193, 17, 10, _derived(b193, 17)),
                                (b193, 65, 65, _derived(b193, 65)), (b193, 66, 0, alt), (b193, 5, 10, alt), (b128, mx, 0, alt)]]
    raw += [(COMMON_ROOTS[0], _dirty_extract(b193, 17, 0, _derived(b193, 17)))]
    raw += [(COMMON_ROOTS[1], encode(['bytes', 'uint256', 'uint256'], [_pat(n, 7), o, l]))
            for n, o, l in [(64, 0, 0), (64, 0, 1), (64, 0, 17), (64, 0, 32), (64, 0, 33), (97, 19, 25), (97, 33, 32), (97, 34, 0), (64, mx, 0)]]
    raw += [(COMMON_ROOTS[2], encode(['bytes', 'bytes', 'uint256'], [_pat(97, 3), b, o]))
            for b, o in [(_pat(64, 99), 0), (_pat(81, 99), 17), (_pat(128, 5), 33), (_pat(65, 99), 34), (_pat(65, 99), mx)]]
    if via_ir:
        raw += [(VIA_IR_ONLY, encode(['bytes', 'bytes32', 'address'], [b, o.to_bytes(32, 'big'), exp]))
                for b, o, exp in [(b128, 0, _derived(b128, 0)), (b128, 0, alt), (b193, 17, _derived(b193, 17)),
                                  (b193, 65, _derived(b193, 65)), (b193, 66, alt), (b128, mx, alt)]]
    return [{'id': str(i), 'function': sig.split('(')[0], 'sender': SENDER, 'target': caller, 'value': '0x0',
             'args': [int.from_bytes(p[j:j + 32], 'big') for j in range(0, len(p), 32)],
             'data': '0x' + keccak(text=sig)[:4].hex() + p.hex(), 'timestamp': 1_000_000_100 + i, 'blockNumber': 2 + i}
            for i, (sig, p) in enumerate(raw)]

def run_rejections(output, only=None):
    cases = [c for c in REJECTIONS if only is None or c[0] == only]
    if not cases: raise HarnessError(f'unknown rejection case: {only}')
    for name, body, sig, diag, via_ir in cases:
        d = (output / f'rej-{name}').resolve(); d.mkdir(parents=True, exist_ok=True)
        (d / 'F.sol').write_text(f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\ncontract C {{ {body} }}\n')
        drv, art = d / 'Check.lean', d / 'Check.olean'
        drv.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import tested from "{d}" entry "F.sol"\n'
                       f'  using {{ evmVersion := "osaka", viaIR := {"true" if via_ir else "false"}, optimizerRuns := some 200, bytecodeHash := "none" }}\n  contract C\n  function {sig}\n')
        res = subprocess.run(['lake', 'env', 'lean', str(drv), '-o', str(art)], text=True, capture_output=True, timeout=180)
        if res.returncode == 0 or art.exists() or diag not in (res.stdout + res.stderr):
            raise SystemExit(f'{name}: expected exact located rejection {diag!r}\n{res.stdout}{res.stderr}')

def campaign(directory, pipeline, shrink_attempts=0):
    d = Path(directory).resolve(); d.mkdir(parents=True, exist_ok=True)
    src = FIXTURE.read_text(); (d / 'Sequence.sol').write_text(src)
    via_ir = pipeline == 'via-ir'
    roots = COMMON_ROOTS + ([VIA_IR_ONLY] if via_ir else [])
    tpl = DRIVER.read_text().replace(ANCHOR, f'from "{d}" entry "Sequence.sol"')
    if not via_ir:
        tpl = tpl.replace('viaIR := true', 'viaIR := false').replace('  function dirtyAddressFromKeccak(bytes, bytes32, address)\n', '')
    drv = d / 'Driver.lean'; drv.write_text(tpl); opt = {'enabled': True, 'runs': 200}
    cc = solc_compile({'language': 'Solidity', 'sources': {'Sequence.sol': {'content': src}},
                       'settings': {'evmVersion': 'osaka', 'viaIR': via_ir, 'optimizer': opt, 'metadata': {'bytecodeHash': 'none'},
                                    'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}}, d, d / 'solc')['contracts']['Sequence.sol']['YulBytesCursorLoadKeccak']
    write_json(d / 'selectors.json', [int(cc['evm']['methodIdentifiers'][s], 16) for s in roots])
    command(['lake', 'env', 'lean', '--run', drv, 'compile', d / 'selectors.json', d / 'model.yul'], timeout=900, log=d / 'compile.log')
    gen = solc_compile({'language': 'Yul', 'sources': {'Model.yul': {'content': (d / 'model.yul').read_text()}},
                        'settings': {'evmVersion': 'osaka', 'optimizer': opt, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}}, d, d / 'compiled-solc')['contracts']['Model.yul']
    ca, cb, caller = '0x' + cc['evm']['bytecode']['object'], '0x' + next(iter(gen.values()))['evm']['bytecode']['object'], '0x' + keccak(rlp_encode_sender())[-20:].hex()
    calls, n = build_calls(caller, via_ir), [0]
    replay = lambda seq, tag: replay_three_routes(seq, {'source': EVM(d / f'{tag}A', [ca], []), 'model': Denote(d / f'{tag}B', drv, caller, []), 'compiled': EVM(d / f'{tag}C', [cb], [])})
    res = replay(calls, 'full-'); write_json(d / 'campaign.json', {'pipeline': pipeline, 'transactions': calls, **res})
    if res['divergences'] and shrink_attempts > 0:
        write_json(d / 'reduced.json', shrink_sequence(calls, lambda s: (n.__setitem__(0, n[0] + 1), replay(s, f's{n[0]}-')['divergences'])[1], max_attempts=shrink_attempts))
    return 1 if res['divergences'] else 0

def main():
    ap = argparse.ArgumentParser(description=__doc__); ap.add_argument('--output', type=Path)
    ap.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    ap.add_argument('--only'); ap.add_argument('--shrink-attempts', type=int, default=0); args = ap.parse_args()
    out = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='yul-bytes-cursor-load-keccak-', dir='.lake')).resolve())
    out.mkdir(parents=True, exist_ok=True)
    if args.only is not None: return run_rejections(out, args.only) or 0
    pipes = args.pipeline or ['via-ir', 'legacy']
    for pipe in pipes:
        t = out if args.pipeline and len(pipes) == 1 else out / pipe
        if campaign(t, pipe, args.shrink_attempts): raise SystemExit(f'yul-bytes-cursor-load-keccak divergence ({pipe}): {t}')
    if not args.pipeline: run_rejections(out / 'rejections')
    print(f'yul-bytes-cursor-load-keccak passed ({", ".join(pipes)}): {out}')

if __name__ == '__main__': sys.exit(main() or 0)
