"""A/B/C differential and rejection checks for bounded Yul byte-buffer `mload`."""
import argparse, subprocess, sys, tempfile
from pathlib import Path
from eth_abi import encode
from eth_utils import keccak
from .anvil import SequenceAdapter as EVM
from .check_byte_exact_return import SENDER, rlp_encode_sender
from .denote import SequenceAdapter as Denote
from .engine import HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/YulByteBufferLoad.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulByteBufferLoadModel.lean')
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "YulByteBufferLoad.sol"'
ROOTS = ['decodeLoop(bytes,bytes,uint256)', 'readWindow(bytes,bytes,uint256)',
         'readCommuted(bytes,uint256)', 'readHeadAndByte(bytes,bytes,uint256)',
         'readDerived(uint256,uint256,uint256,uint8)']
MSG = 'YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload'
MSG_B, MSG_SS = MSG + ': byte-buffer read range is not proved within the payload', MSG + ': ShortStrings byte buffer'
MSG_NI = 'storage array index narrower than uint256 in a function that loads a word across the length word'
REJECTIONS = [
    ('unguarded-dynamic', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { assembly { r := mload(add(b, add(o, 0x20))) } }', 'f(bytes,uint256)', MSG_B),
    ('off-by-one', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { require(o + 31 <= b.length); assembly { r := mload(add(b, add(o, 0x20))) } }', 'f(bytes,uint256)', MSG_B),
    ('narrow-byte-oob', 'function f(bytes memory b, uint256 i) external pure returns (uint256 r) { require(i <= b.length); assembly { r := byte(0, mload(add(b, add(i, 0x20)))) } }', 'f(bytes,uint256)', MSG_B),
    ('narrow-shr-oob', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { require(o + 1 <= b.length); assembly { r := shr(247, mload(add(b, add(o, 0x20)))) } }', 'f(bytes,uint256)', MSG_B),
    ('header-offset-zero', 'function f(bytes memory b) external pure returns (uint256 r) { assembly { r := mload(add(b, 0)) } }', 'f(bytes)', MSG),
    ('header-not-last-parameter', 'function f(bytes memory b, bytes memory c) external pure returns (uint256 r) { assembly { r := mload(add(b, 0x10)) } r += c.length; }', 'f(bytes,bytes)', MSG_B),
    ('header-before-array-parameter', 'function f(bytes memory b, uint256[] memory c) external pure returns (uint256 r) { assembly { r := mload(add(b, 0x10)) } r += c.length; }', 'f(bytes,uint256[])', MSG_B),
    ('header-after-encoding', 'function f(bytes memory b) external pure returns (uint256 r) { bytes memory e = abi.encode(uint256(7)); assembly { r := mload(add(b, 0x10)) } r += e.length; }', 'f(bytes)', MSG_B),
    ('header-after-struct', 'struct S { uint256 x; uint256 y; } function f(bytes memory b) external pure returns (uint256 r) { S memory s = S(type(uint256).max, 2); assembly { r := mload(add(b, 0x10)) } r ^= s.x; }', 'f(bytes)', MSG_B),
    ('header-after-event', 'event E(uint256 x); function f(bytes memory b) external returns (uint256 r) { emit E(7); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('header-under-modifier', 'event E(uint256 x); modifier m() { emit E(7); _; } function f(bytes memory b) external m returns (uint256 r) { assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('header-calldata-copy', 'function g(bytes memory b) internal pure returns (uint256 r) { assembly { r := mload(add(b, 0x10)) } } function f(bytes calldata b) external pure returns (uint256 r) { r = g(b); }', 'f(bytes)', MSG_B),
    ('header-storage-copy', 'bytes s; function f() external view returns (uint256 r) { bytes memory b = s; assembly { r := mload(add(b, 0x10)) } }', 'f()', MSG_B),
    ('header-packed-short', 'function f(uint8 x) external pure returns (uint256 r) { bytes memory b = abi.encodePacked(x); assembly { r := mload(add(b, 0x10)) } }', 'f(uint8)', MSG_B),
    ('header-guard-short', 'function f(bytes calldata c) external pure returns (uint256 r) { require(c.length >= 15); bytes memory b = c; assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('header-constant-local', 'bytes constant K = hex"040b12191f"; function f(bytes memory b) external pure returns (uint256 r) { bytes memory q = K; assembly { r := mload(add(b, 0x10)) } r ^= q.length; }', 'f(bytes)', MSG_B),
    ('header-constant-argument', 'bytes constant K = hex"040b12191f"; function n(bytes memory x) internal pure returns (uint256) { return x.length; } function f(bytes memory b) external pure returns (uint256 r) { uint256 z = n(K); assembly { r := mload(add(b, 0x10)) } r ^= z; }', 'f(bytes)', MSG_B),
    ('header-constant-using-for', 'using L for bytes; bytes constant K = hex"040b12191f"; function f(bytes memory b) external pure returns (uint256 r) { uint256 z = K.n(); assembly { r := mload(add(b, 0x10)) } r ^= z; } } library L { function n(bytes memory x) internal pure returns (uint256) { return x.length; }', 'f(bytes)', MSG_B),
    ('header-constant-branch', 'bytes constant K = hex"040b12191f"; function f(bytes memory b, uint256 x) external pure returns (uint256 r) { if (x > 1) { bytes memory q = K; x = q.length; } assembly { r := mload(add(b, 0x10)) } r ^= x; }', 'f(bytes,uint256)', MSG_B),
    ('header-constant-statement', 'bytes constant K = hex"040b12191f"; function f(bytes memory b) external pure returns (uint256 r) { K; assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('header-string-constant-statement', 'string constant K = "abcdefghij"; function f(bytes memory b) external pure returns (uint256 r) { K; assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('header-constant-in-helper', 'bytes constant K = hex"040b12191f"; function g(bytes memory b) internal pure returns (uint256 r) { K; assembly { r := mload(add(b, 0x10)) } } function f(bytes memory b) external pure returns (uint256 r) { r = g(b); }', 'f(bytes)', MSG_B),
    ('header-message-byte', 'function f(bytes memory b) external pure returns (uint256 r, uint256 z) { z = uint8(msg.data[3]); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('header-message-byte-computed', 'function f(bytes memory b, uint256 x) external pure returns (uint256 r, uint256 z) { z = uint8(msg.data[x]); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes,uint256)', MSG_B),
    ('header-element-byte', 'function f(bytes memory b, bytes[] calldata q) external pure returns (uint256 r, uint256 z) { z = uint8(q[0][1]); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes,bytes[])', MSG_B),
    ('header-member-byte', 'struct S { uint256 a; bytes b; } struct T { S d; } function f(bytes memory b, S calldata s) external pure returns (uint256 r, uint256 z) { z = uint8(s.b[0]); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes,S)', MSG_B),
    ('header-nested-member-byte', 'struct S { uint256 a; bytes b; } struct T { S d; } function f(bytes memory b, T calldata t) external pure returns (uint256 r, uint256 z) { z = uint8(t.d.b[1]); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes,T)', MSG_B),
    ('header-element-member-byte', 'struct S { uint256 a; bytes b; } struct T { S d; } function f(bytes memory b, S[] calldata q) external pure returns (uint256 r, uint256 z) { z = uint8(q[0].b[1]); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes,S[])', MSG_B),
    ('header-message-byte-loop', 'function f(bytes memory b) external pure returns (uint256 r, uint256 z) { for (uint256 i = 0; i < 2; i++) { uint256 w; assembly { w := mload(add(b, 0x10)) } r ^= w; z += uint8(msg.data[i]); } }', 'f(bytes)', MSG_B),
    ('header-payload-write', 'function f(bytes memory b) external pure returns (uint256 r) { b[0] = bytes1(0x05); assembly { r := mload(add(b, 0x10)) } }', 'f(bytes)', MSG_B),
    ('narrow-index-fixed-read', 'uint256[3] a; function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } r = a[v]; }', 'f(bytes)', MSG_NI),
    ('narrow-index-dynamic-read', 'uint256[] a; function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } r = a[v]; }', 'f(bytes)', MSG_NI),
    ('narrow-index-write', 'uint256[3] a; function f(bytes memory b) external { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } a[v] = 9; }', 'f(bytes)', MSG_NI),
    ('narrow-index-compound-write', 'uint256[] a; function f(bytes memory b) external { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } a[v] += 1; }', 'f(bytes)', MSG_NI),
    ('narrow-index-delete', 'uint256[3] a; function f(bytes memory b) external { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } delete a[v]; }', 'f(bytes)', MSG_NI),
    ('narrow-index-copied', 'uint256[3] a; function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } uint8 u = v; r = a[u]; }', 'f(bytes)', MSG_NI),
    ('narrow-index-helper', 'uint256[3] a; function g(uint8 i) internal view returns (uint256) { return a[i]; } function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } r = g(v); }', 'f(bytes)', MSG_NI),
    ('narrow-index-modifier', 'uint256[3] a; modifier m(uint8 i) { require(a[i] == 0); _; } function g(uint8 i) internal view m(i) returns (uint256) { return 1; } function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } r = g(v); }', 'f(bytes)', MSG_NI),
    ('narrow-index-mapping-member', 'struct S { uint256 x; uint256[] l; } mapping(uint256 => S) a; function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } r = a[1].l[v]; }', 'f(bytes)', MSG_NI),
    ('narrow-index-struct-elements', 'struct S { uint256 x; uint256 y; } S[] a; function f(bytes memory b) external view returns (uint256 r) { require(b.length >= 2); uint8 v; assembly { v := mload(add(b, 1)) } r = a[v].y; }', 'f(bytes)', MSG_NI),
    ('narrow-index-past-end', 'uint256[3] a; function f(bytes memory b) external view returns (uint256 r) { uint8 v; assembly { v := mload(add(b, 0x21)) } r = a[v]; }', 'f(bytes)', MSG_B),
    ('past-end-not-last', 'function f(bytes memory b, bytes memory c) external pure returns (uint256 r) { assembly { r := mload(add(b, 0x21)) } r += c.length; }', 'f(bytes,bytes)', MSG_B),
    ('dynamic-below-32', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { require(o <= b.length); assembly { r := mload(add(b, o)) } }', 'f(bytes,uint256)', MSG_B),
    ('wrapping-sub', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { assembly { r := mload(add(b, add(sub(o, 1), 0x20))) } }', 'f(bytes,uint256)', MSG_B),
    ('wrapping-mul-stride', 'function f(bytes memory b, uint256 i) external pure returns (uint256 r) { assembly { r := mload(add(b, add(mul(0x41, i), 0x20))) } }', 'f(bytes,uint256)', MSG_B),
    ('unchecked-add-wrap', 'function f(bytes memory b, uint256 o) external pure returns (uint256 r) { unchecked { require(o + 32 <= b.length); } assembly { r := mload(add(b, add(o, 0x20))) } }', 'f(bytes,uint256)', MSG_B),
    ('reassigned-after-guard', 'function f(bytes memory a, bytes memory b, uint256 o, bool k) external pure returns (uint256 r) { require(o + 32 <= a.length); bytes memory p = a; if (k) p = b; assembly { r := mload(add(p, add(o, 0x20))) } }', 'f(bytes,bytes,uint256,bool)', MSG_B),
    ('short-string-alias', 'function _s(bytes32 v) internal pure returns (string memory) { string memory s = new string(32); assembly ("memory-safe") { mstore(s, 200) mstore(add(s, 0x20), v) } return s; } function f(bytes32 v, uint256 o) external pure returns (uint256 r) { bytes memory a = new bytes(32); for (uint256 i = 0; i < 2; i++) { require(o + 32 <= a.length); assembly { r := mload(add(a, add(o, 0x20))) } a = bytes(_s(v)); } }', 'f(bytes32,uint256)', MSG_SS),
    ('two-buffers', 'function f(bytes memory a, bytes memory b) external pure returns (uint256 r) { assembly { r := mload(add(a, b)) } }', 'f(bytes,bytes)', MSG),
    ('staticcall-returndata', 'function f(address t, uint256 o) external view returns (uint256 r) { bytes memory p = hex""; (bool ok, bytes memory d) = t.staticcall(p); require(ok && o + 32 <= d.length); assembly { r := mload(add(d, add(o, 0x20))) } }', 'f(address,uint256)', 'Yul word load from low-level staticcall return data is outside this slice'),
]
_pat = lambda n: bytes(((i * 37 + 13) & 0xff) for i in range(n))
def _dirty(a, b, u):
    ea, eb = encode(['uint256'], [len(a)]) + a + b'\xff' * ((-len(a)) % 32), encode(['uint256'], [len(b)]) + b + b'\xee' * ((-len(b)) % 32)
    return encode(['uint256', 'uint256', 'uint256'], [96, 96 + len(ea), u]) + ea + eb

def build_calls(caller):
    nxt, mx, bbu = _pat(37), (1 << 256) - 1, ['bytes', 'bytes', 'uint256']
    raw = [(ROOTS[0], encode(bbu, [_pat(n), nxt, c])) for n, c in [(0, 0), (64, 1), (65, 0), (65, 1), (66, 1), (129, 2), (130, 2), (130, 3), (65, (1 << 256) // 65 + 1)]]
    raw += [(ROOTS[0], _dirty(_pat(65), nxt, 1)), (ROOTS[1], _dirty(_pat(33), nxt, 1))]
    raw += [(ROOTS[1], encode(bbu, [_pat(n), nxt, o])) for n, os in [(0, [0]), (1, [0]), (31, [0]), (32, [0, 1]), (33, [0, 1, 2]), (64, [0, 1, 17, 31, 32, 33, mx - 15, mx]), (65, [33, 34])] for o in os]
    raw += [(ROOTS[2], encode(['bytes', 'uint256'], [_pat(n), o])) for n, os in [(0, [0, 32]), (32, [0, 31, 32, 33]), (65, [32, 33, 45, 65, 66, mx])] for o in os]
    raw += [(ROOTS[3], _dirty(_pat(n), nxt, i)) for n, is_ in [(0, [0]), (1, [0, 1]), (31, [0, 30, 31]), (32, [31, 32]), (33, [0, 32, 33])] for i in is_]
    x, y = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20, (1 << 255) | 0xfedcba9876543210
    raw += [(ROOTS[4], encode(['uint256', 'uint256', 'uint256', 'uint8'], [x, y, o, 0xa7])) for o in (0, 1, 15, 31, 32, 33, mx)]
    return [{'id': str(i), 'function': sig.split('(')[0], 'sender': SENDER, 'target': caller, 'value': '0x0',
             'args': [int.from_bytes(p[j:j + 32], 'big') for j in range(0, len(p), 32)],
             'data': '0x' + keccak(text=sig)[:4].hex() + p.hex(), 'timestamp': 1_000_000_100 + i, 'blockNumber': 2 + i}
            for i, (sig, p) in enumerate(raw)]

def run_rejections(output, only=None):
    cases = [c for c in REJECTIONS if only is None or c[0] == only]
    if not cases: raise HarnessError(f'unknown rejection case: {only}')
    for name, body, sig, diag in cases:
        d = (output / f'rej-{name}').resolve(); d.mkdir(parents=True, exist_ok=True)
        (d / 'F.sol').write_text(f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\ncontract C {{ {body} }}\n')
        drv, art = d / 'Check.lean', d / 'Check.olean'
        drv.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import tested from "{d}" entry "F.sol"\n'
                       f'  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }}\n  contract C\n  function {sig}\n')
        res = subprocess.run(['lake', 'env', 'lean', str(drv), '-o', str(art)], text=True, capture_output=True, timeout=180)
        if res.returncode == 0 or art.exists() or diag not in (res.stdout + res.stderr):
            raise SystemExit(f'{name}: expected exact located rejection {diag!r}\n{res.stdout}{res.stderr}')

def campaign(directory, pipeline, shrink_attempts=0):
    d = Path(directory).resolve(); d.mkdir(parents=True, exist_ok=True)
    src = FIXTURE.read_text(); (d / 'Sequence.sol').write_text(src)
    tpl = DRIVER.read_text().replace(ANCHOR, f'from "{d}" entry "Sequence.sol"')
    drv = d / 'Driver.lean'; drv.write_text(tpl.replace('viaIR := true', 'viaIR := false') if pipeline == 'legacy' else tpl)
    opt = {'enabled': True, 'runs': 200}
    cc = solc_compile({'language': 'Solidity', 'sources': {'Sequence.sol': {'content': src}},
                       'settings': {'evmVersion': 'osaka', 'viaIR': pipeline == 'via-ir', 'optimizer': opt, 'metadata': {'bytecodeHash': 'none'},
                                    'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}}, d, d / 'solc')['contracts']['Sequence.sol']['YulByteBufferLoad']
    write_json(d / 'selectors.json', [int(cc['evm']['methodIdentifiers'][s], 16) for s in ROOTS])
    command(['lake', 'env', 'lean', '--run', drv, 'compile', d / 'selectors.json', d / 'model.yul'], timeout=900, log=d / 'compile.log')
    gen = solc_compile({'language': 'Yul', 'sources': {'Model.yul': {'content': (d / 'model.yul').read_text()}},
                        'settings': {'evmVersion': 'osaka', 'optimizer': opt, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}}, d, d / 'compiled-solc')['contracts']['Model.yul']
    ca, cb, caller = '0x' + cc['evm']['bytecode']['object'], '0x' + next(iter(gen.values()))['evm']['bytecode']['object'], '0x' + keccak(rlp_encode_sender())[-20:].hex()
    calls, n = build_calls(caller), [0]
    replay = lambda seq, tag: replay_three_routes(seq, {'source': EVM(d / f'{tag}A', [ca], []), 'model': Denote(d / f'{tag}B', drv, caller, []), 'compiled': EVM(d / f'{tag}C', [cb], [])})
    res = replay(calls, 'full-')
    write_json(d / 'campaign.json', {'pipeline': pipeline, 'transactions': calls, **res})
    if res['divergences'] and shrink_attempts > 0:
        write_json(d / 'reduced.json', shrink_sequence(calls, lambda s: (n.__setitem__(0, n[0] + 1), replay(s, f's{n[0]}-')['divergences'])[1], max_attempts=shrink_attempts))
    return 1 if res['divergences'] else 0

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path); ap.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    ap.add_argument('--only'); ap.add_argument('--shrink-attempts', type=int, default=0)
    args = ap.parse_args()
    out = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='yul-byte-buffer-load-', dir='.lake')).resolve())
    out.mkdir(parents=True, exist_ok=True)
    if args.only is not None: return run_rejections(out, args.only) or 0
    pipes = args.pipeline or ['via-ir', 'legacy']
    for pipe in pipes:
        t = out if args.pipeline and len(pipes) == 1 else out / pipe
        if campaign(t, pipe, args.shrink_attempts): raise SystemExit(f'yul-byte-buffer-load divergence ({pipe}): {t}')
    if not args.pipeline: run_rejections(out / 'rejections')
    print(f'yul-byte-buffer-load passed ({", ".join(pipes)}): {out}')

if __name__ == '__main__': sys.exit(main() or 0)
