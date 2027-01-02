"""A/B/C differential and rejection checks for constants read by inline assembly (#3289).

A constant is bound by its declaration: a parameter, local, named result, import alias, or a
constant of another library or base contract with the same name must not stand in for it.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_byte_exact_return import SENDER, rlp_encode_sender
from .denote import SequenceAdapter as Denote
from .engine import HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

SMOKE = Path('Contracts/SolidityImportSmoke')
CONTRACT = 'YulConstantBinding'
SOURCES = ('YulConstantBinding.sol', 'YulConstantBindingValues.sol')
WORDS = [0, 1, 5, 7, 11, 22, 44, 66, 255, 256, 2**160 + 5, 2**255 + 2, 2**256 - 1]
HEADER = '// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n'

# name, source after the pragma, root, marker of the reported position, message
REJECTIONS = [
    # `box.slot` of a storage pointer that shares its name with a state variable.
    ('shadowed-storage-slot',
     'struct Box { uint256 v; }\ncontract C {\n    Box internal box;\n    Box internal pad;\n'
     '    function f(uint256) external view returns (uint256 r) {\n        Box storage box = pad;\n'
     '        assembly { r := sload(box.slot) }\n    }\n}\n',
     'f(uint256)', 'box.slot)', 'unbound Yul identifier box.slot'),
]


def roots(contract):
    """The word-argument roots the campaign model of `contract` imports."""
    found = re.findall(r'^  function (\w+)\(uint256\)$',
                       (SMOKE / f'{contract}Model.lean').read_text(), re.M)
    if not found:
        raise HarnessError(f'no imported roots found for {contract}')
    return [f'{name}(uint256)' for name in found]


def build_calls(contract, words, caller):
    rows = [(sig, word) for sig in roots(contract) for word in words]
    return [{'id': str(i), 'function': sig.split('(')[0], 'sender': SENDER, 'target': caller,
             'value': '0x0', 'args': [word],
             'data': '0x' + (keccak(text=sig)[:4] + word.to_bytes(32, 'big')).hex(),
             'timestamp': 1_000_000_100 + i, 'blockNumber': 2 + i}
            for i, (sig, word) in enumerate(rows)]


def campaign(directory, pipeline, contract, sources, words, shrink_attempts=0):
    """Replay every root on every word: source EVM, Denote and the compiled model."""
    d = Path(directory).resolve()
    d.mkdir(parents=True, exist_ok=True)
    texts = {name: (SMOKE / name).read_text() for name in sources}
    for name, text in texts.items():
        (d / name).write_text(text)
    template = (SMOKE / f'{contract}Model.lean').read_text()
    anchor = f'from "{SMOKE}" entry "{contract}.sol"'
    # A model whose functions import on the legacy pipeline only says so itself.
    profile = 'viaIR := true' if pipeline != 'legacy' or 'viaIR := true' in template else 'viaIR := false'
    if template.count(anchor) != 1 or template.count(profile) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    template = template.replace(anchor, f'from "{d}" entry "{contract}.sol"')
    if pipeline == 'legacy':
        template = template.replace(profile, 'viaIR := false')
    driver = d / 'Driver.lean'
    driver.write_text(template)
    evm_version = re.search(r'evmVersion := "(\w+)"', template).group(1)
    optimizer = {'enabled': True, 'runs': 200}
    source = solc_compile({
        'language': 'Solidity',
        'sources': {name: {'content': text} for name, text in texts.items()},
        'settings': {'evmVersion': evm_version, 'viaIR': pipeline == 'via-ir',
                     'optimizer': optimizer, 'metadata': {'bytecodeHash': 'none'},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object',
                                                     'evm.methodIdentifiers']}}},
    }, d, d / 'solc')['contracts'][f'{contract}.sol'][contract]
    write_json(d / 'selectors.json',
               [int(source['evm']['methodIdentifiers'][sig], 16) for sig in roots(contract)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', d / 'selectors.json',
             d / 'model.yul'], timeout=1800, log=d / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (d / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': optimizer,
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, d, d / 'compiled-solc')['contracts']['Model.yul']
    code_a = '0x' + source['evm']['bytecode']['object']
    code_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    caller = '0x' + keccak(rlp_encode_sender())[-20:].hex()
    calls, attempt = build_calls(contract, words, caller), [0]

    def replay(sequence, tag):
        return replay_three_routes(sequence, {
            'source': EVM(d / f'{tag}A', [code_a], []),
            'model': Denote(d / f'{tag}B', driver, caller, []),
            'compiled': EVM(d / f'{tag}C', [code_c], []),
        })

    def diverges(sequence):
        attempt[0] += 1
        return replay(sequence, f's{attempt[0]}-')['divergences']

    result = replay(calls, 'full-')
    write_json(d / 'campaign.json', {'pipeline': pipeline, 'transactions': calls, **result})
    if result['divergences'] and shrink_attempts > 0:
        write_json(d / 'reduced.json',
                   shrink_sequence(calls, diverges, max_attempts=shrink_attempts))
    return 1 if result['divergences'] else 0


def run_rejections(output, rows, only=None):
    """Each source must be refused at the exact position of its marker, on both pipelines or on
    those a sixth field names; on the other one, or without a message, it is a positive control
    and must import."""
    cases = [row for row in rows if only is None or row[0] == only]
    if not cases:
        raise HarnessError(f'unknown rejection case: {only}')
    for name, source, root, marker, refusal, *refused_by in cases:
        text = HEADER + source
        start = text.index(marker)
        line = text.count('\n', 0, start) + 1
        column = start - text.rfind('\n', 0, start)
        for pipeline in ('via-ir', 'legacy'):
            message = refusal if not refused_by or pipeline in refused_by[0] else None
            d = (output / f'rejection-{name}-{pipeline}').resolve()
            d.mkdir(parents=True, exist_ok=True)
            (d / 'F.sol').write_text(text)
            driver, artifact = d / 'Check.lean', d / 'Check.olean'
            driver.write_text(
                f'import Compiler.SolidityImport.Import\nsolidity_import tested from "{d}" '
                'entry "F.sol"\n  using { evmVersion := "osaka", '
                f'viaIR := {"true" if pipeline == "via-ir" else "false"}, '
                'optimizerRuns := some 200, bytecodeHash := "none" }\n'
                f'  contract C\n  function {root}\n')
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    text=True, capture_output=True, timeout=600)
            log = result.stdout + result.stderr
            (d / 'check.log').write_text(log)
            if message is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{name}: positive control failed [{pipeline}]\n{log}')
                continue
            located = any(f'F.sol:{line}:{column}' in row and message in row
                          for row in log.splitlines())
            if result.returncode == 0 or artifact.exists() or not located:
                # `{name}: expected exact located rejection` is what
                # `check_memory_call_mutations.py` matches.
                raise SystemExit(f'{name}: expected exact located rejection {message!r} at '
                                 f'F.sol:{line}:{column} ({pipeline})\n{log}')


def run(description, label, contract, sources, words, rejections, argv=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    parser.add_argument('--only')
    parser.add_argument('--shrink-attempts', type=int, default=0)
    args = parser.parse_args(argv)
    out = (args.output or Path(tempfile.mkdtemp(prefix=f'{label}-', dir='.lake'))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.only is not None:
        run_rejections(out, rejections, args.only)
        return 0
    pipelines = args.pipeline or ['via-ir', 'legacy']
    for pipeline in pipelines:
        target = out if args.pipeline and len(pipelines) == 1 else out / pipeline
        if campaign(target, pipeline, contract, sources, words, args.shrink_attempts):
            raise SystemExit(f'{label} divergence ({pipeline}): {target}')
    if rejections and not args.pipeline:
        run_rejections(out / 'rejections', rejections)
    print(f'{label} passed ({", ".join(pipelines)}): {out}')
    return 0


if __name__ == '__main__':
    sys.exit(run(__doc__, 'yul-constant-binding', CONTRACT, SOURCES, WORDS, REJECTIONS))
