"""Bounded inline-assembly `extcodecopy` into scratch memory across solc EVM, Denote, and compiled Yul."""
import argparse, hashlib, sys, tempfile
from pathlib import Path
from eth_abi import decode, encode
from eth_utils import keccak
from .anvil import Anvil, SequenceAdapter as EVM
from .check_extcodehash import EMPTY, PREFIX, address as mk_addr
from .check_self_code_length import PROBE, SENDER
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, command, solc_compile, write_json
from .stateful import replay_three_routes
FIXTURE = Path('Contracts/SolidityImportSmoke/YulExtCodeCopySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulExtCodeCopySequenceModel.lean')
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "YulExtCodeCopySequence.sol"'
DELEGATED = '0x000000000000000000000000000000000000d31e'
RUNTIMES = [bytes.fromhex(h) for h in ('42', '1234', 'abcdef', '5f5ff300')] + [
    bytes((13 * i + 5) % 256 for i in range(n)) for n in (31, 32, 33, 70)]
SIGS = [('selfMarkers', []), ('hasSelfMarker', []), ('copySlices', ['address']),
        ('copyWideAndMasked', ['address']), ('copyZeroHugeDirty', ['uint256']),
        ('copyPreservesHeap', ['address', 'address']), ('copyDirtyHeap', ['address']),
        ('recordPrefix', ['address']), ('revertSlice', ['address'])]
TYPES = dict(SIGS)
def mk_calls(specs, target, blk):
    return [{'id': str(i), 'function': fn, 'sender': SENDER, 'target': target, 'value': '0x0',
             'args': [int.from_bytes(enc[j:j + 32], 'big') for j in range(0, len(enc), 32)],
             'data': '0x' + keccak(text=f'{fn}({",".join(TYPES[fn])})')[:4].hex() + enc.hex(),
             'timestamp': 1000000100 + i, 'blockNumber': blk + i}
            for i, (fn, vals) in enumerate(specs) for enc in [encode(TYPES[fn], vals) if TYPES[fn] else b'']]
def run_anvil(d, impl_bc, body):
    with Anvil(d, hardfork='osaka') as n:
        dep = n.rpc('eth_accounts')[0]
        return body(n, dep, n.transact({'from': dep, 'data': impl_bc, 'gas': hex(10_000_000)})['receipt']['contractAddress'])
def etched(n, _dep, im, code_fn, calls):
    n.rpc('anvil_setCode', DELEGATED, code_fn(im))
    return [(n.rpc('evm_setNextBlockTimestamp', c['timestamp']), n.observe(n.transact(
        {'from': c['sender'], 'to': DELEGATED, 'data': c['data'], 'value': '0x0', 'gas': hex(5_000_000)}), c['id'], []))[1] for c in calls]
def ctor(n, dep, im, probe_bc, calls):
    arg = encode(['address', 'bytes[]'], [im, [bytes.fromhex(c['data'][2:]) for c in calls]])
    pr = n.transact({'from': dep, 'data': probe_bc + arg.hex(), 'gas': hex(10_000_000)})['receipt']['contractAddress']
    oks, res = decode(['bool[]', 'bytes[]'], bytes.fromhex(n.rpc('eth_getCode', pr, 'latest')[2:]))
    return [{'status': 'ok' if o else 'revert', 'data': '0x' + r.hex()} for o, r in zip(oks, res, strict=True)]
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--no-via-ir', '--legacy', action='store_true', dest='legacy')
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    out = (args.output or Path(tempfile.mkdtemp(prefix='yul-extcodecopy-', dir=ROOT / '.lake'))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    src = FIXTURE.read_text(); (out / 'Sequence.sol').write_text(src)
    drv = out / 'Driver.lean'
    txt = DRIVER.read_text().replace(ANCHOR, f'from "{out}" entry "Sequence.sol"')
    drv.write_text(txt.replace('viaIR := true', 'viaIR := false') if args.legacy else txt)
    sel = {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}
    opt = {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 200}}
    comp = solc_compile({'language': 'Solidity', 'sources': {'Sequence.sol': {'content': src}, 'Probe.sol': {'content': PROBE}},
                         'settings': {**opt, 'viaIR': not args.legacy, 'metadata': {'bytecodeHash': 'none'}, 'outputSelection': sel}},
                        out, out / 'solc', solc=SOLC)['contracts']
    fx = comp['Sequence.sol']['YulExtCodeCopyFixture']; ids = fx['evm']['methodIdentifiers']
    write_json(out / 'selectors.json', [int(ids[f'{f}({",".join(t)})'], 16) for f, t in SIGS])
    command(['lake', 'env', 'lean', '--run', drv, 'compile', out / 'selectors.json', out / 'model.yul'], timeout=900, log=out / 'compile.log')
    yul = solc_compile({'language': 'Yul', 'sources': {'M.yul': {'content': (out / 'model.yul').read_text()}},
                        'settings': {**opt, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}},
                       out, out / 'compiled-solc', solc=SOLC)['contracts']['M.yul']
    bc_a, rt_a = '0x' + fx['evm']['bytecode']['object'], '0x' + fx['evm']['deployedBytecode']['object']
    bc_c = '0x' + next(iter(yul.values()))['evm']['bytecode']['object']
    probe_bc = '0x' + comp['Probe.sol']['ConstructionProbe']['evm']['bytecode']['object']
    impl, coded = mk_addr(0), [mk_addr(i + 1) for i in range(len(RUNTIMES))]
    inits = ['0x' + (PREFIX + r).hex() for r in RUNTIMES]
    specs = [('hasSelfMarker', []), ('copyPreservesHeap', [coded[-1], coded[0]]),
             ('copyPreservesHeap', [coded[-1], EMPTY]), ('recordPrefix', [coded[2]])]
    for a in [*coded, EMPTY, SENDER]:
        specs += [(f, [a]) for f in ('copySlices', 'copyWideAndMasked', 'copyDirtyHeap', 'recordPrefix', 'revertSlice')]
        specs.append(('copyZeroHugeDirty', [(0xdeadbeef << 160) | int(a, 16)]))
    calls = mk_calls(specs, impl, len(inits) + 2)
    res = replay_three_routes(calls, {'source': EVM(out / 'A', [bc_a, *inits]), 'compiled': EVM(out / 'C', [bc_c, *inits]),
        'model': Denote(out / 'B', drv, impl, byte_call_environment={}, self_code=rt_a,
                        account_code=[(a, '0x' + r.hex()) for a, r in zip(coded, RUNTIMES, strict=True)])})
    write_json(out / 'direct.json', res)
    if res['divergences']:
        write_json(out / 'divergence.json', {'context': 'direct', 'divergences': res['divergences']}); return 1
    assert res['observations']['source'][0]['data'] == '0x' + '00' * 32
    sc, ccalls = mk_calls([('selfMarkers', [])], DELEGATED, 2), mk_calls([('selfMarkers', [])], mk_addr(1), 3)
    for tag, fn, exp in (('delegated', lambda im: '0xef0100' + im[2:].lower(), (True, True, 0xef0100)),
                         ('clone', lambda im: '0x363d3d373d3d3d363d73' + im[2:].lower() + '5af43d82803e903d91602b57fd5bf3', (False, False, 0x363d3d))):
        a = run_anvil(out / f'{tag}-A', bc_a, lambda n, d, i, f=fn: etched(n, d, i, f, sc))
        c = run_anvil(out / f'{tag}-C', bc_c, lambda n, d, i, f=fn: etched(n, d, i, f, sc))
        b = Denote(out / f'{tag}-B', drv, DELEGATED, self_code=fn(impl))(sc, [[]])
        if not (a == b == c):
            write_json(out / 'divergence.json', {'context': tag, 'a': a, 'b': b, 'c': c}); return 1
        assert decode(['bool', 'bool', 'uint256'], bytes.fromhex(a[0]['data'][2:])) == exp
    ca = run_anvil(out / 'ctor-A', bc_a, lambda n, d, i: ctor(n, d, i, probe_bc, ccalls))
    cc = run_anvil(out / 'ctor-C', bc_c, lambda n, d, i: ctor(n, d, i, probe_bc, ccalls))
    cb = [{'status': r['status'], 'data': r['data']} for r in Denote(out / 'ctor-B', drv, mk_addr(1))(ccalls, [[]])]
    if not (ca == cb == cc):
        write_json(out / 'divergence.json', {'context': 'construction', 'a': ca, 'b': cb, 'c': cc}); return 1
    assert decode(['bool', 'bool', 'uint256'], bytes.fromhex(ca[0]['data'][2:])) == (False, False, 0)
    write_json(out / 'summary.json', {'passed': True, 'legacy': args.legacy, 'sourceSha256': hashlib.sha256(src.encode()).hexdigest()})
    print(f'yul-extcodecopy ({"legacy" if args.legacy else "via-IR"}) passed: {out}')
    return 0
if __name__ == '__main__':
    sys.exit(main())
