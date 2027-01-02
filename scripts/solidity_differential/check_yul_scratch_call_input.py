"""A/B/C differential and located rejections for Yul scratch-base call inputs."""
import argparse, random, subprocess, sys, tempfile
from pathlib import Path
SMOKE = Path('Contracts/SolidityImportSmoke')
FIXTURE, DRIVER = SMOKE / 'YulScratchCallInputSequence.sol', SMOKE / 'YulScratchCallInputSequenceModel.lean'
ORACLE, RESPONDER = SMOKE / 'InterfaceWordStaticCallOracle.sol', SMOKE / 'ExternalCodeAndLowLevelCallResponder.sol'
ANCHOR, WORD = f'from "{SMOKE}" entry "{FIXTURE.name}"', (1 << 256) - 1
ESC = 'Yul scratch base pointer ptr cannot escape or be used outside bounded mstore, keccak256, revert or a call input'
FP = 'Yul reads of the free-memory pointer may only restore it or place a bubbled revert'
NC, OOB = 'Yul scratch {} input length must be a compile-time constant', 'Yul scratch staticcall input range [{}, {}) exceeds static bound 4096'
UNW = 'Yul scratch {} input range [{}, {}) reads unwritten bytes above mload(0x40)'
OUT = 'Yul staticcall output must be a bytes memory payload or scratch bytes this block wrote below 0x40'
P, W0, FC, ID = 'let ptr := mload(0x40)', 'let ptr := mload(0x40) mstore(ptr, n)', 'YulFunctionCall', 'YulIdentifier'
REJECTIONS = [
    ('pos-control', f'{W0} ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', None),
    ('ptr-as-out-offset', f'{W0} ok := staticcall(gas(), t, ptr, 0x20, ptr, 0x20)', ('ptr, 0x20)', ID, ESC)),
    ('ptr-as-out-zero', f'{W0} ok := staticcall(gas(), t, ptr, 0x20, ptr, 0)', ('ptr, 0)', ID, ESC)),
    ('ptr-only-out', f'{P} ok := staticcall(gas(), t, 0, 0, ptr, 0x20)', ('mload(0x40)', FC, FP)),
    ('ptr-as-target', f'{W0} ok := staticcall(gas(), ptr, ptr, 0x20, 0, 0)', ('ptr, ptr', ID, ESC)),
    ('ptr-as-value', f'{W0} ok := call(gas(), t, ptr, ptr, 0x20, 0, 0)', ('ptr, ptr', ID, ESC)),
    ('ptr-as-in-size', f'{W0} ok := staticcall(gas(), t, ptr, ptr, 0, 0)', ('ptr, 0, 0)', ID, NC.format('staticcall'))),
    ('ptr-as-out-size', f'{W0} ok := staticcall(gas(), t, ptr, 0x20, 0, ptr)', ('ptr)', ID, ESC)),
    ('call-nonzero-val', f'{W0} ok := call(gas(), t, 1, ptr, 0x20, 0, 0)', ('1, ptr', 'YulLiteral', 'Yul call with a nonzero value is outside this slice')),
    ('unwritten-empty', f'{P} ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 32))),
    ('unwritten-gap', f'{W0} mstore(add(ptr, 0x40), n) ok := staticcall(gas(), t, ptr, 0x60, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 96))),
    ('unwritten-tail', f'{W0} ok := staticcall(gas(), t, ptr, 0x21, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 33))),
    ('unwritten-if', f'{P} if n {{ mstore(ptr, n) }} ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 32))),
    ('unwritten-switch', f'{P} switch n case 0 {{ mstore(ptr, 1) }} case 1 {{ mstore(ptr, 2) }} ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 32))),
    ('unwritten-for', f'{P} for {{ let i := 0 }} lt(i, 1) {{ i := add(i, 1) }} {{ mstore(ptr, i) }} ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 32))),
    ('dynamic-offset', f'{W0} ok := staticcall(gas(), t, add(ptr, n), 0x20, 0, 0)', ('n), 0x20', ID, 'Yul scratch offset from ptr must be a compile-time constant')),
    ('dynamic-size', f'{W0} ok := staticcall(gas(), t, ptr, n, 0, 0)', ('n, 0, 0)', ID, NC.format('staticcall'))),
    ('oob-size', f'{W0} ok := staticcall(gas(), t, ptr, 0x1001, 0, 0)', ('staticcall(', FC, OOB.format(0, 4097))),
    ('oob-offset-zero', f'{P} ok := staticcall(gas(), t, add(ptr, 0x1001), 0, 0, 0)', ('staticcall(', FC, OOB.format(4097, 4097))),
    ('dirty-fp-before', f'mstore(0x28, 0) {P} ok := staticcall(gas(), t, ptr, 0, 0, 0)', ('mload(0x40)', FC, 'Yul mload(0x40) cannot read a dirtied free-memory pointer')),
    ('dirty-fp-after', f'{W0} mstore(0x28, 0) ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('staticcall(', FC, 'Yul scratch staticcall cannot use a dirtied free-memory pointer')),
    ('ptr-alias', f'{W0} let q := add(ptr, 0) ok := staticcall(gas(), t, ptr, 0x20, 0, 0) ok := and(ok, q)', ('ptr, 0) ok', ID, ESC)),
    ('ptr-reassign', f'{W0} ptr := add(ptr, 0x20) ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('ptr := add', 'YulAssignment', 'Yul scratch base pointer ptr cannot be reassigned')),
    ('bump-fp', f'{W0} mstore(0x40, add(ptr, 0x20)) ok := staticcall(gas(), t, ptr, 0x20, 0, 0)', ('ptr, 0x20, 0, 0)', ID, OUT.replace('output', 'input').replace('scratch ', '').replace('0x40', '0x80'))),
    ('sibling-no-call', f'{{ {W0} }} {{ let ptr := 0 ok := staticcall(gas(), t, ptr, 0, 0, 0) }}', ('mload(0x40)', FC, 'Yul scratch base pointer ptr requires at least one bounded keccak256, revert, or call over it')),
    ('unwritten-out', f'{W0} ok := staticcall(gas(), t, ptr, 0x20, 0x00, 0x20)', ('0x00, 0x20)', 'YulLiteral', OUT)),
    ('delegate-unwritten', f'{P} ok := delegatecall(gas(), t, ptr, 0x20, 0, 0)', ('delegatecall(', FC, UNW.format('delegatecall', 0, 32))),
    ('ptr-as-gas', f'{W0} ok := staticcall(ptr, t, ptr, 0x20, 0, 0)', ('ptr, t', ID, 'Yul staticcall must forward gas()')),
    ('mstore8-tail', f'{W0} mstore8(add(ptr, 0x20), n) ok := staticcall(gas(), t, ptr, 0x22, 0, 0)', ('staticcall(', FC, UNW.format('staticcall', 0, 34))),
    ('call-dyn-size', f'{W0} ok := call(gas(), t, 0, ptr, n, 0, 0)', ('n, 0, 0)', ID, NC.format('call'))),
]
def run_rejections(output, only=None):
    nl = b'\n'; output.mkdir(parents=True, exist_ok=True)
    selected = [c for c in REJECTIONS if not only or c[0] == only]
    if not selected: raise SystemExit(f'unknown rejection case: {only}')
    for name, body, exp in selected:
        d = output / name; d.mkdir(exist_ok=True)
        src = f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\ncontract C {{\n    function f(address t, uint256 n) external returns (bool ok) {{\n        assembly {{ {body} }}\n    }}\n}}\n'
        (d / 'Fixture.sol').write_text(src); drv, art = d / 'Check.lean', d / 'Check.olean'
        drv.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import tested from "{d}" entry "Fixture.sol"\n  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}\n  contract C\n  function f(address,uint256)\n')
        res = subprocess.run(['lake', 'env', 'lean', str(drv), '-o', str(art)], text=True, capture_output=True, timeout=300)
        log = res.stdout + res.stderr; (d / 'check.log').write_text(log)
        if exp is None and (res.returncode or not art.exists()): raise SystemExit(f'{name}: positive control failed\n{log}')
        if exp is not None:
            pre = src[:src.index(exp[0])].encode()
            diag = f'Fixture.sol:{pre.count(nl) + 1}:{len(pre) - pre.rfind(nl)}: {exp[1]}: [solidity-import:unsupported] {exp[2]}'
            if res.returncode == 0 or art.exists() or diag not in log: raise SystemExit(f'{name}: expected exact located rejection {diag!r}\n{log}')
        print(f'pass yul-scratch-call-input-rej-{name}', flush=True)
    return 0

def run_pipeline(d, via_ir, count, seed, shrink_attempts, profile):
    from eth_abi import encode
    from eth_utils import keccak
    from .check_yul_memory_call import (Denote, EMPTY, EVM, SENDER, SETTINGS, SOLC, address,
        command, replay_three_routes, roots, shrink_sequence, solc_compile, write_json)
    d.mkdir(parents=True, exist_ok=True); src, tmpl = FIXTURE.read_text(), DRIVER.read_text()
    (d / 'Sequence.sol').write_text(src); drv = d / 'Driver.lean'
    rend = tmpl.replace(ANCHOR, f'from "{d}" entry "Sequence.sol"')
    drv.write_text(rend if via_ir else rend.replace('viaIR := true', 'viaIR := false', 1))
    sel_out = {'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}}
    comp = solc_compile({'language': 'Solidity', 'sources': {'Sequence.sol': {'content': src}, ORACLE.name: {'content': ORACLE.read_text()}, RESPONDER.name: {'content': RESPONDER.read_text()}},
        'settings': {**SETTINGS, 'viaIR': via_ir, **sel_out}}, d, d / 'solc', solc=SOLC)['contracts']
    info = comp['Sequence.sol']['YulScratchCallInputFixture']
    write_json(d / 'selectors.json', [int(info['evm']['methodIdentifiers'][s], 16) for s in roots(tmpl)])
    command(['lake', 'env', 'lean', '--run', drv, 'compile', d / 'selectors.json', d / 'model.yul'], timeout=900, log=d / 'compile.log')
    gen = solc_compile({'language': 'Yul', 'sources': {'Model.yul': {'content': (d / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466}, **sel_out}}, d, d / 'c-solc', solc=SOLC)['contracts']['Model.yul']
    ca, cc = '0x' + info['evm']['bytecode']['object'], '0x' + next(iter(gen.values()))['evm']['bytecode']['object']
    rsel = keccak(text='recordFive(uint256,uint256,uint256,uint256,uint256)')[:4]
    specs = {
        'oracle': (ORACLE.name, 'WordStaticOracle', ['uint256', 'bool', 'uint256', 'uint256'], [(0, False, 32, WORD), (1, False, 32, WORD), (7, True, 36, WORD), (0, False, 0, WORD)], 'word-static-oracle-v1'),
        'responder': (RESPONDER.name, 'RecordingCallResponder', ['uint256', 'bool', 'uint256'], [(1, False, 32), (0, False, 0), (9, True, 4)], 'recording-call-responder-v1'),
        'identity': (None, None, None, [], 'identity-precompile-v1'),
    }
    chosen, total = (list(specs) if profile == 'all' else [profile]), 0
    for mode in chosen:
        fn, cn, tys, params, prog = specs[mode]; sub, caller = d / mode, address(0); sub.mkdir(exist_ok=True)
        accts, mock = [address(i + 1) for i in range(len(params))], (comp[fn][cn]['evm'] if fn else None)
        deploys = ['0x' + mock['bytecode']['object'] + encode(tys, list(p)).hex() for p in params] if mock else []
        code = [(a, '0x' + mock['deployedBytecode']['object']) for a in accts] if mock else []
        init = [(a, f'0x{s:064x}', f'0x{int(v):064x}') for a, ps in zip(accts, params) for s, v in enumerate(ps)]
        rng, calls, b32 = random.Random(seed + len(mode)), [], lambda k: ((k * 0x9e3779b97f4a7c15 + 0x12345) & WORD).to_bytes(32, 'big')
        def add(sig, vals):
            i, enc = len(calls), encode([t for t in sig[sig.index('(') + 1:-1].split(',') if t], vals)
            calls.append({'id': str(i), 'function': sig[:sig.index('(')], 'args': [int.from_bytes(enc[k:k + 32], 'big') for k in range(0, len(enc), 32)],
                'sender': SENDER, 'target': caller, 'data': '0x' + keccak(text=sig)[:4].hex() + enc.hex(), 'value': '0x0', 'timestamp': 1000000100 + i, 'blockNumber': len(params) + 2 + i})
        for t in ((*accts, EMPTY) if mode != 'identity' else ()):
            add('staticFive(address,bytes32,bytes32,bytes32,uint256,uint256)', [t, b32(1), b32(2), b32(3), 4, 5])
            if mode == 'oracle':
                for s in (0, 1, 2, 3): add('staticSlice(address,uint256,bytes32,bytes32)', [t, s, b32(6 + s), b32(10 + s)])
            else:
                for a0 in (11, 0): add('callFour(address,uint256,uint256,uint256,uint256)', [t, a0, 22, 33, 44])
        for k in ((1, 2, 3) if mode == 'identity' else ()):
            add('echoFive(bytes32,bytes32,bytes32,uint256,uint256)', [b32(k), b32(k + 10), b32(k + 20), k * 17, WORD - k])
        for row in ([rsel, 1, 2, 3, 4, 5], [rsel, 0, 2, 3, 4, 5], [rsel, 1, 0, 3, 4, 5], [bytes.fromhex('deadbeef'), 1, 2, 3, 4, 5]):
            add('delegateFive(bytes4,uint256,uint256,uint256,uint256,uint256)', row)
        add('read()', [])
        while len(calls) < count and mode == 'oracle':
            add('staticSlice(address,uint256,bytes32,bytes32)', [rng.choice((*accts, EMPTY)), rng.randrange(4), rng.randbytes(32), rng.randbytes(32)])
        env = {'program': prog, 'gas': '1000000', 'accounts': [str(int(a, 16)) for a in accts], 'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))]}
        ads = {'source': EVM(sub / 'A', [ca, *deploys], init), 'model': Denote(sub / 'B', drv, caller, init, byte_call_environment=env, account_code=code), 'compiled': EVM(sub / 'C', [cc, *deploys], init)}
        res = replay_three_routes(calls, ads); write_json(sub / 'campaign.json', {'mode': mode, 'divergences': res['divergences'], 'count': len(calls)})
        if res['divergences']:
            write_json(d / 'divergence.json', {'mode': mode, 'divergences': res['divergences'][:5], 'reduced': shrink_sequence(calls, lambda txs: replay_three_routes(txs, ads)['divergences'], max_attempts=shrink_attempts)})
            return 1
        total += len(calls)
    write_json(d / 'summary.json', {'passed': True, 'viaIR': via_ir, 'profiles': chosen, 'transactions': total})
    print(f'pass yul-scratch-call-input viaIR={via_ir} profiles={chosen} txs={total}', flush=True); return 0

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rejections', action='store_true'); p.add_argument('--only'); p.add_argument('--no-via-ir', action='store_true')
    p.add_argument('--profile', choices=('all', 'oracle', 'responder', 'identity'), default='all')
    p.add_argument('--transactions', type=int, default=36); p.add_argument('--seed', type=int, default=3209)
    p.add_argument('--shrink-attempts', type=int, default=40); p.add_argument('--output', type=Path)
    a = p.parse_args(); out = a.output.resolve() if a.output else Path(tempfile.mkdtemp(prefix='yul-scratch-call-in-', dir='.lake')).resolve()
    return run_rejections(out, a.only) if a.rejections else run_pipeline(out, not a.no_via_ir, a.transactions, a.seed, a.shrink_attempts, a.profile)

if __name__ == '__main__': sys.exit(main())
