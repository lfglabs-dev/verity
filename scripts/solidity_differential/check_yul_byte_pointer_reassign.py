"""A/B/C differential and rejection checks for bounded Yul `bytes memory` pointer reassignment."""
import argparse, subprocess, sys, tempfile
from pathlib import Path
from eth_abi import encode
from eth_utils import keccak
from .anvil import SequenceAdapter as EVM
from .check_byte_exact_return import SENDER
from .denote import SequenceAdapter as Denote
from .engine import HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence
FIXTURE, ORACLE, DRIVER = Path('Contracts/SolidityImportSmoke/YulBytePointerReassign.sol'), Path('Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol'), Path('Contracts/SolidityImportSmoke/YulBytePointerReassignModel.lean')
ANCHOR, ROOTS = 'from "Contracts/SolidityImportSmoke" entry "YulBytePointerReassign.sol"', ['extractAndCall(address,bytes32,bytes,uint256)', 'rootAndHelper(bytes,uint256)', 'branchLoopChain(bytes,bytes,uint256,bool,uint256)']
M_PTR = 'Yul bytes memory pointer reassignment'; M_BND, M_SS, M_CLOB = M_PTR + ': sub-slice header and payload range is not proved within the source buffer', M_PTR + ': ShortStrings byte buffer', M_PTR + ' cannot alias a mutated byte buffer'
M_ML = 'YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload: byte-buffer read range is not proved within the payload'
REJECTIONS = [
    ('unguarded-repoint', 'function f(bytes memory b, uint256 o) external pure returns (uint256) { bytes memory p; assembly { p := add(add(b, o), 0x20) } return p.length; }', 'f(bytes,uint256)', M_BND),
    ('missing-payload-bound', 'function f(bytes memory b, uint256 o) external pure returns (uint256) { require(o + 32 <= b.length); bytes memory p; assembly { p := add(add(b, o), 0x20) } return p.length; }', 'f(bytes,uint256)', M_BND),
    ('off-by-one-payload', 'function f(bytes memory b, uint256 o) external pure returns (uint256) { require(o + 32 <= b.length); uint256 l; assembly { l := mload(add(add(b, o), 0x20)) } require(o + 31 + l <= b.length); bytes memory p; assembly { p := add(add(b, o), 0x20) } return p.length; }', 'f(bytes,uint256)', M_BND),
    ('below-header-const', 'function f(bytes memory b) external pure returns (uint256) { bytes memory p; assembly { p := add(b, 0x10) } return p.length; }', 'f(bytes)', M_PTR + ' offset must be 0 or at least 0x20'),
    ('below-header-dynamic', 'function f(bytes memory b, uint256 o) external pure returns (uint256) { require(b.length >= 96); uint256 l; assembly { l := mload(add(b, 0x20)) } require(32 + l <= b.length); bytes memory p; assembly { p := add(b, 0x20) } uint256 l2; assembly { l2 := mload(add(b, 0x30)) } require(o == 16); require(o + l2 <= p.length); bytes memory q; assembly { q := add(p, o) } return q.length; }', 'f(bytes,uint256)', M_BND),
    ('arbitrary-word', 'function f(uint256 w) external pure returns (uint256) { bytes memory p; assembly { p := w } return p.length; }', 'f(uint256)', M_PTR + ' requires an in-bounds buffer address'),
    ('zero-pointer', 'function f() external pure returns (uint256) { bytes memory p; assembly { p := 0 } return p.length; }', 'f()', M_PTR + ' requires an in-bounds buffer address'),
    ('free-pointer-repoint', 'function f(uint256 o) external pure returns (uint256) { bytes memory p; assembly { p := add(mload(0x40), o) } return p.length; }', 'f(uint256)', M_PTR + ' requires an in-bounds buffer address'),
    ('raw-pointer-escape', 'function f(bytes memory b) external pure returns (uint256 h) { assembly { h := b } }', 'f(bytes)', 'unbound Yul identifier b'),
    ('unchecked-add-wrap', 'function f(bytes memory b, uint256 o) external pure returns (uint256) { require(o + 32 <= b.length); uint256 l; assembly { l := mload(add(add(b, o), 0x20)) } unchecked { require(o + 32 + l <= b.length); } bytes memory p; assembly { p := add(add(b, o), 0x20) } return p.length; }', 'f(bytes,uint256)', M_BND),
    ('mutated-source-buf', 'function f(bytes memory b) external pure returns (uint256) { require(64 <= b.length); uint256 l; assembly { l := mload(add(b, 0x20)) } require(32 + l <= b.length); bytes memory p; assembly { p := add(b, 0x20) } b[31] = bytes1(uint8(0xff)); return p.length; }', 'f(bytes)', M_CLOB),
    ('mutated-via-mcopy', 'function f(bytes memory b) external pure returns (uint256) { require(64 <= b.length); uint256 l; assembly { l := mload(add(b, 0x20)) } require(32 + l <= b.length); bytes memory p; assembly { p := add(b, 0x20) mcopy(add(b, 0x20), add(b, 0x40), 32) } return p.length; }', 'f(bytes)', M_CLOB),
    ('unguarded-mload-after-repoint', 'function f(bytes memory b, uint256 o) external pure returns (bytes32 w) { require(o + 32 <= b.length); uint256 l; assembly { l := mload(add(add(b, o), 0x20)) } require(o + 32 + l <= b.length); bytes memory p; assembly { p := add(add(b, o), 0x20) w := mload(add(p, 0x20)) } }', 'f(bytes,uint256)', M_ML),
    ('unguarded-mload-loop-backedge', 'function f(bytes memory b, uint256 o) external pure returns (bytes32 w) { require(o + 32 <= b.length); uint256 l; assembly { l := mload(add(add(b, o), 0x20)) } require(o + 32 + l <= b.length); bytes memory p = b; for (uint256 i = 0; i < 2; ++i) { assembly { w := mload(add(p, 0x20)) p := add(add(b, o), 0x20) } } }', 'f(bytes,uint256)', M_ML),
    ('short-string-source', 'function _s(bytes32 v) internal pure returns (string memory) { string memory s = new string(32); assembly ("memory-safe") { mstore(s, 200) mstore(add(s, 0x20), v) } return s; } function f(bytes32 v) external pure returns (uint256) { bytes memory a = new bytes(64); bytes memory p; for (uint256 i = 0; i < 2; i++) { require(64 <= a.length); uint256 l; assembly { l := mload(add(a, 0x20)) } require(32 + l <= a.length); assembly { p := add(a, 0x20) } a = bytes(_s(v)); } return p.length; }', 'f(bytes32)', M_SS),
    ('staticcall-returndata-source', 'function f(address t, uint256 o) external view returns (uint256) { bytes memory q = hex""; (bool ok, bytes memory d) = t.staticcall(q); require(ok && o + 32 <= d.length); uint256 l; assembly { l := mload(add(add(d, o), 0x20)) } require(o + 32 + l <= d.length); bytes memory p; assembly { p := add(add(d, o), 0x20) } return p.length; }', 'f(address,uint256)', 'Yul word load from low-level staticcall return data is outside this slice'),
    ('stale-memload-after-mstore', 'function f(bytes memory b, uint256 o) external pure returns (uint256) { require(o + 32 <= b.length); uint256 l; assembly { l := mload(add(add(b, o), 0x20)) } require(o + 32 + l <= b.length); bytes memory p; assembly { mstore(0, 1) p := add(add(b, o), 0x20) } return p.length; }', 'f(bytes,uint256)', M_BND),
    *[(f'mutated-via-root-{op}', f'function f(address t, bytes memory b) external returns (uint256, uint256) {{ require(b.length >= 64); uint256 l; assembly {{ l := mload(add(b, 0x20)) }} require(32 + l <= b.length); bytes memory p; assembly {{ p := add(b, 0x20) }} bool ok; assembly {{ ok := {op}(gas(), t, {"0, " if op == "call" else ""}add(b, 0x20), mload(b), add(b, 0x20), mload(b)) }} require(ok); return (p.length, l); }}', 'f(address,bytes)', M_CLOB) for op in ('staticcall', 'call', 'delegatecall')],
    ('mutated-via-mstore8', 'function f(uint256 n) external pure returns (uint256, uint256) { unchecked { uint256 size = 96; bytes memory b = new bytes(size); bytes memory q = b; uint256 l; assembly { l := mload(add(q, 0x20)) } require(l <= 32 && q.length == 96); bytes memory p; assembly { p := add(q, 0x20) mstore8(add(b, 0x3f), n) } return (p.length, l); } }', 'f(uint256)', M_CLOB),
    ('mutated-via-array-alias-mcopy', 'function f(bytes[] memory a) external pure returns (uint256) { bytes memory b = a[0]; bytes memory q = a[0]; require(b.length >= 64 && b.length < 1000 && q.length < 1000); uint256 l; assembly { l := mload(add(b, 0x20)) } require(32 + l <= b.length); bytes memory p; assembly { p := add(b, 0x20) } assembly { mcopy(add(q, 0x20), add(q, 0x40), 32) } return p.length; }', 'f(bytes[])', M_CLOB),
    ('mutated-via-array-alias-staticcall', 'function f(address t, bytes[] memory a) external view returns (uint256) { bytes memory b = a[0]; bytes memory q = a[0]; require(b.length >= 64 && b.length < 1000 && q.length < 1000); uint256 l; assembly { l := mload(add(b, 0x20)) } require(32 + l <= b.length); bytes memory p; assembly { p := add(b, 0x20) } bool ok; assembly { ok := staticcall(gas(), t, add(q, 0x20), mload(q), add(q, 0x20), mload(q)) } require(ok); return p.length; }', 'f(address,bytes[])', M_CLOB),
    ('mutated-via-struct-array-alias-mcopy', 'struct S { bytes data; } function f(S[] memory a) external pure returns (uint256) { bytes memory b = a[0].data; bytes memory q = a[0].data; require(b.length >= 64 && b.length < 1000 && q.length < 1000); uint256 l; assembly { l := mload(add(b, 0x20)) } require(32 + l <= b.length); bytes memory p; assembly { p := add(b, 0x20) } assembly { mcopy(add(q, 0x20), add(q, 0x40), 32) } return p.length; }', 'f((bytes)[])', M_CLOB),
]
_pat = lambda n, s=13: bytes(((i * 37 + s) & 0xff) for i in range(n))
_embed = lambda pre, payload, suf=b'': pre + len(payload).to_bytes(32, 'big') + payload + suf
_addr = lambda n: '0x' + keccak(bytes([0xd6, 0x94]) + bytes.fromhex(SENDER[2:]) + bytes([0x80 if n == 0 else n]))[-20:].hex()
def build_calls(caller, ok_oracle, rev_oracle):
    mx, tag = (1 << 256) - 1, bytes.fromhex('11' * 32)
    b0, b1, b17 = _embed(b'', _pat(0), b'\xaa\xbb'), _embed(b'\xee' * 7, _pat(1, 5), b'\xff' * 35), _embed(b'\xdd' * 19, _pat(17, 9), b'\xcc' * 20)
    b32, b65, boob = _embed(b'', _pat(32, 3), b'\x99' * 4), _embed(b'\xab', _pat(65, 21), b'\x77' * 10), b'\x11' + (100).to_bytes(32, 'big') + _pat(10)
    raw = [(ROOTS[0], encode(['address', 'bytes32', 'bytes', 'uint256'], [ok_oracle, tag, buf, off])) for buf, off in [(b0, 0), (b1, 7), (b17, 19), (b32, 0), (b65, 1), (b1, 8), (boob, 1), (b32, 1), (b32, mx)]] + [(ROOTS[0], encode(['address', 'bytes32', 'bytes', 'uint256'], [rev_oracle, tag, b17, 19]))]
    raw += [(ROOTS[1], encode(['bytes', 'uint256'], [buf, off])) for buf, off in [(b0, 0), (b1, 7), (b17, 19), (b32, 0), (b65, 1), (boob, 1), (b32, mx)]]
    nested, loop_a = _embed(b'\x42' * 5, _embed(b'', _pat(19, 41), b'\xfe'), b'\x12' * 3), _embed(b'', _pat(0)) + _embed(b'', _pat(13, 7)) + b'\x55' * 19
    raw += [(ROOTS[2], encode(['bytes', 'bytes', 'uint256', 'bool', 'uint256'], [loop_a, b, off, tk, cnt])) for b, off, tk, cnt in [(nested, 5, True, 0), (nested, 5, True, 2), (b17, 19, True, 3), (b17, 0, False, 1), (b65, 1, True, 2), (nested, 5, True, 4), (boob, 1, True, 1)]]
    return [{'id': str(i), 'function': sig.split('(')[0], 'sender': SENDER, 'target': caller, 'value': '0x0', 'args': [int.from_bytes(p[j:j + 32], 'big') for j in range(0, len(p), 32)],
             'data': '0x' + keccak(text=sig)[:4].hex() + p.hex(), 'timestamp': 1_000_000_100 + i, 'blockNumber': 4 + i} for i, (sig, p) in enumerate(raw)]
def run_rejections(output, only=None):
    cases = [c for c in REJECTIONS if only is None or c[0] == only]
    if not cases: raise HarnessError(f'unknown rejection case: {only}')
    for name, body, sig, diag in cases:
        d = (output / f'rej-{name}').resolve(); d.mkdir(parents=True, exist_ok=True)
        (d / 'F.sol').write_text(f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\ncontract C {{ {body} }}\n')
        drv, art = d / 'Check.lean', d / 'Check.olean'
        drv.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import tested from "{d}" entry "F.sol"\n  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }}\n  contract C\n  function {sig}\n')
        res = subprocess.run(['lake', 'env', 'lean', str(drv), '-o', str(art)], text=True, capture_output=True, timeout=180)
        if res.returncode == 0 or art.exists() or diag not in (res.stdout + res.stderr):
            raise SystemExit(f'{name}: expected exact located rejection {diag!r}\n{res.stdout}{res.stderr}')
def campaign(directory, pipeline, shrink_attempts=0):
    d = Path(directory).resolve(); d.mkdir(parents=True, exist_ok=True); src = FIXTURE.read_text(); (d / 'Sequence.sol').write_text(src)
    tpl = DRIVER.read_text().replace(ANCHOR, f'from "{d}" entry "Sequence.sol"'); drv = d / 'Driver.lean'; drv.write_text(tpl.replace('viaIR := true', 'viaIR := false') if pipeline == 'legacy' else tpl); opt = {'enabled': True, 'runs': 200}
    cc = solc_compile({'language': 'Solidity', 'sources': {'Sequence.sol': {'content': src}, 'O.sol': {'content': ORACLE.read_text()}},
                       'settings': {'evmVersion': 'osaka', 'viaIR': pipeline == 'via-ir', 'optimizer': opt, 'metadata': {'bytecodeHash': 'none'}, 'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}}, d, d / 'solc')['contracts']
    main_c, ora_c = cc['Sequence.sol']['YulBytePointerReassign'], cc['O.sol']['WordStaticOracle']['evm']['bytecode']['object']
    write_json(d / 'selectors.json', [int(main_c['evm']['methodIdentifiers'][s], 16) for s in ROOTS])
    command(['lake', 'env', 'lean', '--run', drv, 'compile', d / 'selectors.json', d / 'model.yul'], timeout=900, log=d / 'compile.log')
    gen = solc_compile({'language': 'Yul', 'sources': {'Model.yul': {'content': (d / 'model.yul').read_text()}}, 'settings': {'evmVersion': 'osaka', 'optimizer': opt, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}}, d, d / 'compiled-solc')['contracts']['Model.yul']
    word = (1 << 256) - 1; oracles = [(0, False, 32, word), (0, True, 32, word)]
    o_codes, caller, o_addrs = ['0x' + ora_c + encode(['uint256', 'bool', 'uint256', 'uint256'], list(p)).hex() for p in oracles], _addr(0), [_addr(1), _addr(2)]
    ext_storage = [(a, '0x' + s.to_bytes(32, 'big').hex(), '0x' + int(v).to_bytes(32, 'big').hex()) for a, ps in zip(o_addrs, oracles) for s, v in enumerate(ps)]
    env = {'program': 'word-static-oracle-v1', 'accounts': [str(int(a, 16)) for a in o_addrs], 'emptyAccounts': [], 'gas': '1000000'}
    ca, cb, calls, n = '0x' + main_c['evm']['bytecode']['object'], '0x' + next(iter(gen.values()))['evm']['bytecode']['object'], build_calls(caller, o_addrs[0], o_addrs[1]), [0]
    replay = lambda seq, tag: replay_three_routes(seq, {'source': EVM(d / f'{tag}A', [ca, *o_codes], []), 'model': Denote(d / f'{tag}B', drv, caller, ext_storage, byte_call_environment=env), 'compiled': EVM(d / f'{tag}C', [cb, *o_codes], [])})
    res = replay(calls, 'full-'); write_json(d / 'campaign.json', {'pipeline': pipeline, 'transactions': calls, **res})
    if res['divergences'] and shrink_attempts > 0:
        write_json(d / 'reduced.json', shrink_sequence(calls, lambda s: (n.__setitem__(0, n[0] + 1), replay(s, f's{n[0]}-')['divergences'])[1], max_attempts=shrink_attempts))
    return 1 if res['divergences'] else 0
def main():
    ap = argparse.ArgumentParser(description=__doc__); ap.add_argument('--output', type=Path); ap.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    ap.add_argument('--only'); ap.add_argument('--shrink-attempts', type=int, default=0); args = ap.parse_args()
    out = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='yul-byte-pointer-reassign-', dir='.lake')).resolve()); out.mkdir(parents=True, exist_ok=True)
    if args.only is not None: return run_rejections(out, args.only) or 0
    pipes = args.pipeline or ['via-ir', 'legacy']
    for pipe in pipes:
        t = out if args.pipeline and len(pipes) == 1 else out / pipe
        if campaign(t, pipe, args.shrink_attempts): raise SystemExit(f'yul-byte-pointer-reassign divergence ({pipe}): {t}')
    if not args.pipeline: run_rejections(out / 'rejections')
    print(f'yul-byte-pointer-reassign passed ({", ".join(pipes)}): {out}')
if __name__ == '__main__': sys.exit(main() or 0)
