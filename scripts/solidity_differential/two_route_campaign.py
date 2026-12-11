"""Shared A/C campaign skeleton: one fixture contract compiled by solc (A) and by the Verity
model of its `solidity_import` driver (C), deployed beside real helper contracts and replayed
transaction by transaction on owned anvil nodes (status, return / revert data, events and
storage). Denote (B) is not run: its external call environment has no program for the
helper contracts. A divergence is shrunk to a deletion-minimal sequence.

`negative_control` replaces the compiled route with solc's bytecode for the fixture with one
source mutation applied, which must diverge.
"""
import hashlib
from pathlib import Path

from .check_calldata_slice_selector_arg import replay_two_routes
from .check_selector_responder import address, roots
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import shrink_sequence

PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.35': '0.8.35+commit.47b9dedd'}
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True,
            'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}


def compile_routes(directory, fixture, driver_path, contract, solc_version, mutant=None):
    """(solc contracts of the fixture, source bytecode, compiled-route bytecode, roots, driver)."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / fixture).read_text()
    template = (ROOT / driver_path).read_text()
    anchor = f'from "Contracts/SolidityImportSmoke" entry "{Path(fixture).name}"'
    (directory / 'Sequence.sol').write_text(source)
    if template.count(anchor) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               'viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(anchor, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    contracts = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**SETTINGS, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol']
    identifiers = contracts[contract]['evm']['methodIdentifiers']
    functions = [f.replace('«', '').replace('»', '') for f in roots(template)]
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + contracts[contract]['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    if mutant is not None:
        if source.count(mutant[0]) != 1:
            raise HarnessError('nonunique negative-control mutation site')
        compiled_code = '0x' + solc_compile({
            'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source.replace(*mutant)}},
            'settings': {**SETTINGS, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, directory, directory / 'mutant-solc', solc=solc)['contracts']['Sequence.sol'][contract][
            'evm']['bytecode']['object']
    return contracts, source_code, compiled_code, functions, source, driver


def replay(directory, calls, source_code, compiled_code, helpers, shrink_attempts, negative_control,
           report):
    """Replay `calls` on both routes (fixture at nonce 0, `helpers` after it); returns
    (exit code, report)."""
    from .anvil import SequenceAdapter as EVM
    write_json(directory / 'transactions.json', calls)
    adapters = {'source': EVM(directory / 'A', [source_code, *helpers]),
                'compiled': EVM(directory / 'C', [compiled_code, *helpers])}
    result = replay_two_routes(calls, adapters)
    report = {**report, 'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences']}
    write_json(directory / 'campaign.json', report)
    if negative_control:
        return (1 if result['divergences'] else 0), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_two_routes(txs, adapters)['divergences'],
                                  max_attempts=max(2, shrink_attempts))
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    return 0, report


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


__all__ = ['address', 'compile_routes', 'replay', 'digest', 'COMPILERS', 'HarnessError', 'write_json']
