"""Actual context importer mutations, with unmodified controls and reduced witnesses."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from solidity_differential.engine import MUTANT_BUILD_TIMEOUT, HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

MUTANTS = {
    'import-msg-sender': ('| "sender" => pure Expr.caller', '| "sender" => pure (Expr.literal 0)'),
    'import-address-this': ('return { pre := #[], expr := .contractAddress }', 'return { pre := #[], expr := .literal 0 }'),
    'import-block-number': ('| "number" => pure Expr.blockNumber', '| "number" => pure (Expr.literal 0)'),
    'import-block-chainid': ('| "chainid" => pure Expr.chainid', '| "chainid" => pure (Expr.literal 0)'),
    'import-yul-basefee': ('| "basefee", #[] => pure { pre, expr := .baseFee }',
                           '| "basefee", #[] => pure { pre, expr := .gasPrice }'),
    'import-yul-gasprice': ('| "gasprice", #[] => pure { pre, expr := .gasPrice }',
                            '| "gasprice", #[] => pure { pre, expr := .baseFee }'),
    'import-yul-basefee-evm-guard': ('| "basefee" => if hasBasefee then some 0 else none',
                                     '| "basefee" => some 0'),
}
FEE_MUTANTS = {'import-yul-basefee', 'import-yul-gasprice'}
GUARD_MUTANTS = {'import-yul-basefee-evm-guard'}


def _run_fee(directory, output, *, via_ir=True):
    config_path = directory / 'Contracts/SolidityImportSmoke/differential-yul-fee-context.json'
    if not via_ir:
        config = json.loads(config_path.read_text())
        config['project'] = str((directory / 'Contracts/SolidityImportSmoke').resolve())
        config['settings'] = {**config.get('settings', {}), 'viaIR': False}
        config_path = output.with_suffix('.config.json')
        config_path.write_text(json.dumps(config, indent=2) + '\n')
    argv = [sys.executable, str(directory / 'scripts/solidity_import_differential.py'),
            '--config', str(config_path), '--output', str(output), '--cases', '8']
    environment = dict(os.environ)
    environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
    result = subprocess.run(argv, cwd=directory, env=environment,
                            text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    report_path = output / 'results.json'
    return result.returncode, (json.loads(report_path.read_text()) if report_path.exists() else {})


def _run_basefee_guard(directory, label):
    case_dir = directory / '.lake' / label
    case_dir.mkdir(parents=True, exist_ok=True)
    (case_dir / 'Fixture.sol').write_text(
        'pragma solidity 0.8.34;\ncontract C {\n'
        '  function checked() external pure returns (uint256 r) {\n'
        '    assembly { function basefee() -> x { x := 0 } r := calldataload(basefee()) }\n'
        '  }\n}\n')
    driver = case_dir / 'Check.lean'
    driver.write_text(
        f'import Compiler.SolidityImport.Import\n'
        f'solidity_import tested from "{case_dir}" entry "Fixture.sol"\n'
        f'  using {{ evmVersion := "berlin", viaIR := true, optimizerRuns := some 466, '
        f'bytecodeHash := "none" }}\n  contract C\n  function checked()\n')
    artifact = case_dir / 'Check.olean'
    artifact.unlink(missing_ok=True)
    result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                            cwd=directory, text=True, capture_output=True, timeout=120)
    text = result.stdout + result.stderr
    log = case_dir / 'check.log'
    log.write_text(text)
    return result.returncode, artifact.exists(), text, str(log)


def run(directory, output):
    argv = [sys.executable, '-m', 'solidity_differential.check_stateful',
            '--model-driver', 'Contracts/SolidityImportSmoke/EnvironmentSequenceModel.lean',
            '--source-fixture', 'Contracts/SolidityImportSmoke/EnvironmentSequence.sol',
            '--transactions', '3', '--seed', '2452', '--shrink-attempts', '30',
            '--output', str(output)]
    environment = dict(os.environ)
    environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
    result = subprocess.run(argv, cwd=directory, env=environment,
                            text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    report = json.loads((output / 'campaign.json').read_text())
    return result.returncode, report


def mutation_campaign(output, selected=None):
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    for name in selected or MUTANTS:
        before, after = MUTANTS[name]
        directory = output / name
        snapshot(directory)
        try:
            source = directory / 'Compiler/SolidityImport/Import.lean'
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f'{name}: nonunique mutation anchor')
            if name in GUARD_MUTANTS:
                rc, exists, out_text, log = _run_basefee_guard(directory, 'guard-baseline')
                if (rc == 0 or exists or 'unsupported Yul builtin basefee' not in out_text
                        or not re.search(r'Fixture\.sol:\d+:\d+:', out_text)):
                    raise HarnessError(f'{name}: guard baseline failed; inspect {log}\n{out_text}')
                source.write_text(text.replace(before, after))
                command(['lake', 'build', 'Compiler.SolidityImport.Import'], cwd=directory,
                        timeout=MUTANT_BUILD_TIMEOUT, log=directory / 'build.log')
                rc, exists, out_text, log = _run_basefee_guard(directory, 'guard-mutated')
                if rc != 0 or not exists:
                    raise HarnessError(f'{name}: mutation survived; inspect {log}\n{out_text}')
                reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                                'baselinePassed': True, 'kind': 'unsupported-order-admission',
                                'log': log})
                write_json(output / 'mutation-results.json', reports)
                print(f'{name}: exact rejection guard removal detected', flush=True)
                continue
            if name in FEE_MUTANTS:
                for label, via_ir in (('baseline', True), ('baseline-legacy', False)):
                    b_out = directory / '.lake' / label
                    b_code, b_rep = _run_fee(directory, b_out, via_ir=via_ir)
                    if b_code != 0 or b_rep.get('cases', 0) <= 0 or b_rep.get('divergences') != []:
                        log = b_out.with_suffix('.log')
                        raise HarnessError(f'{name}: {label} positive control failed ({b_code}); '
                                           f'inspect {log}\n{log.read_text()[-4000:]}')
                source.write_text(text.replace(before, after))
                command(['lake', 'build', 'Compiler.SolidityImport.Import',
                         'Compiler.SolidityImport.Differential'], cwd=directory,
                        timeout=MUTANT_BUILD_TIMEOUT, log=directory / 'build.log')
                campaign = directory / '.lake/mutated'
                code, result = _run_fee(directory, campaign, via_ir=True)
                if code != 1 or not result.get('divergences'):
                    log = campaign.with_suffix('.log')
                    raise HarnessError(f'{name}: mutation survived or errored ({code}); '
                                       f'inspect {log}\n{log.read_text()[-4000:]}')
                reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                                'baselinePassed': True, 'campaign': str(campaign)})
                write_json(output / 'mutation-results.json', reports)
                print(f'{name}: detected', flush=True)
                continue
            baseline_code, baseline = run(directory, directory / '.lake/baseline')
            if baseline_code or not baseline['transactions'] or baseline['divergences']:
                log = directory / '.lake/baseline.log'
                raise HarnessError(
                    f'{name}: unmodified positive control failed (exit {baseline_code}); '
                    f'inspect {log}\n{log.read_text()[-4000:]}\n'
                    f'First divergence: {json.dumps(baseline["divergences"][:1])}')
            source.write_text(text.replace(before, after))
            command(['lake', 'build', 'Compiler.SolidityImport.Import'], cwd=directory,
                    timeout=MUTANT_BUILD_TIMEOUT, log=directory / 'build.log')
            campaign = directory / '.lake/mutated'
            code, result = run(directory, campaign)
            if code == 0 or not result['divergences']:
                raise HarnessError(f'{name}: mutation survived')
            reduced = json.loads((campaign / 'reduced.json').read_text())
            if (not reduced['deletion_minimal'] or len(reduced['transactions']) != 1 or
                    reduced['signature'] != [['data', False, True, False]]):
                raise HarnessError(f'{name}: unexpected or unreproduced minimal witness: {reduced}')
        finally:
            release(directory)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True, 'baselinePassed': True,
                        'witness': reduced, 'campaign': str(campaign)})
        write_json(output / 'mutation-results.json', reports)
        print(f'{name}: detected and reduced', flush=True)
    return {'mutants': reports, 'divergences': []}


def main():
    output = Path(tempfile.mkdtemp(prefix='environment-mutations-', dir='.lake')).resolve()
    mutation_campaign(output)
    print(output)


if __name__ == '__main__':
    main()
