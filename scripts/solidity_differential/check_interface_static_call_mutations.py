"""Typed-interface staticcall mutants in isolated source/cache snapshots.

Runtime mutants must survive an unmodified positive control and then produce an
A/B/C divergence with a reproduced deletion-minimal witness. Admission-guard
mutants must turn a pinned located rejection into a failure of the exact
near-miss check. A mutant that fails to build is invalid, never detected.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from solidity_differential.engine import HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

IMPORT = 'Compiler/SolidityImport/Import.lean'
DENOTE = 'Verity/Core/Model/Denote.lean'
# name: (file, anchor, replacement, kind, rejection case)
MUTANTS = {
    'import-interface-static-selector': (IMPORT,
        'pre := pre.push (.ecm (Compiler.ECM.SolidityStaticCall.uint256Module result selector words.size)',
        'pre := pre.push (.ecm (Compiler.ECM.SolidityStaticCall.uint256Module result (selector + 1) words.size)',
        'runtime', None),
    'import-interface-static-result': (IMPORT,
        '  pure (decoded pre result)\n',
        '  pure { (decoded pre result) with expr := .literal 0 }\n', 'runtime', None),
    'import-interface-static-drop-discarded': (IMPORT,
        'return (← lowerInterfaceStaticCall expression).pre\n',
        'return (← lowerInterfaceStaticCall expression).pre.pop\n', 'runtime', None),
    'denote-interface-static-short': (DENOTE,
        'if observed.returndata.length < 32 then return (.revertWithData [], observed.touched)',
        'if observed.returndata.length < 31 then return (.revertWithData [], observed.touched)',
        'runtime', None),
    'denote-interface-static-revert-bytes': (DENOTE,
        'if !observed.success then return (.revertWithData observed.returndata, observed.touched)',
        'if !observed.success then return (.revertWithData [], observed.touched)',
        'runtime', None),
    # Every assignment skips the order rule: a call in the target's key is lowered target-first.
    'import-interface-static-assignment-order-guard': (IMPORT,
        '  if revertFreeAssignmentTarget target then return none\n',
        '  if true then return none\n', 'admission', 'call-key-target'),
    'import-interface-static-view-guard': (IMPORT,
        'unless optStr decl "stateMutability" == some "view" do',
        'unless true do', 'admission', 'pure'),
    'import-interface-static-receiver-guard': (IMPORT,
        'unless convTypes == #["address"] do',
        'unless convTypes.size == 1 do', 'admission', 'payable-receiver'),
    'import-interface-static-return-guard': (IMPORT,
        'unless returnTypes.size == 1 && ["uint256", "int256", "bytes32", "bytes4", "bool"].contains returnType do',
        'unless returnTypes.size == 1 do', 'admission', 'bytes2-coder-v1'),
    'import-interface-static-narrow-unsigned-guard': (IMPORT,
        '(returnTypes[0]!).startsWith "uint" && (bitsOf (returnTypes[0]!)).any (· < 256)',
        '(bitsOf (returnTypes[0]!)).any (· < 256)', 'admission', 'enum-coder-v1'),
    'import-interface-static-narrow-decode': (IMPORT,
        'let guard := if returnType == "bytes4" || isSupportedExtraReturn then',
        'let guard := if returnType == "bytes4" then', 'runtime', None),
    # #2914: narrow signed words are admitted only under ABI coder v2, and the view route
    # checks their sign extension (the campaign's `-129` and `128` words).
    'import-interface-static-narrow-signed-coder-v1': (IMPORT,
        'let isNarrowSignedReturn := returnTypes.size == 1 && !env.abiCoderV1 &&',
        'let isNarrowSignedReturn := returnTypes.size == 1 &&', 'admission', 'int128-coder-v1'),
    'import-interface-static-signed-decode': (IMPORT,
        'let guard := if returnType == "bytes4" || isSupportedExtraReturn then',
        'let guard := if returnType == "bytes4" || (isSupportedExtraReturn && !isNarrowSignedReturn) then',
        'runtime', None),
    # #2914: `bytes1`..`bytes31` and `enum` words are admitted only under ABI coder v2, and the
    # view route checks an `enum` ordinal against its member count (the campaign's `3` word).
    'import-interface-static-fixed-bytes-enum-coder-v1': (IMPORT,
        'let isFixedBytesOrEnumReturn := returnTypes.size == 1 && !env.abiCoderV1 &&',
        'let isFixedBytesOrEnumReturn := returnTypes.size == 1 &&', 'admission', 'bytes2-coder-v1'),
    'import-interface-static-enum-bound': (IMPORT,
        '(callWordReturnGuard? returnType callEnumBound? word).getD none else none',
        '(callWordReturnGuard? returnType (callEnumBound?.map (· + 1)) word).getD none else none',
        'runtime', None),
    # #2914 follow-up: on the view route, drop only the low-bytes check of a `bytes1`..`bytes31`
    # word (the `enum` bound and every other guard stay); the campaign's dirty `bytes2` words
    # (`1` and `(0xabcd << 240) | (1 << 239)`) revert on source.
    'import-interface-static-fixed-bytes-decode': (IMPORT,
        'let guard := if returnType == "bytes4" || isSupportedExtraReturn then',
        'let guard := if returnType == "bytes4" || (isSupportedExtraReturn && '
        '!(isFixedBytesOrEnumReturn && returnType.startsWith "bytes")) then',
        'runtime', None),
    # #2914: tuple elements `int8`..`int248`, `bytes1`..`bytes31` and `enum` are admitted only for a
    # `view` callee under ABI coder v2.
    'import-interface-multi-narrow-coder-v1': (IMPORT,
        'unless mutability == some "view" && !env.abiCoderV1 do',
        'unless mutability == some "view" do', 'admission', 'int16-tuple-coder-v1'),
    'import-interface-multi-narrow-view': (IMPORT,
        'unless mutability == some "view" && !env.abiCoderV1 do',
        'unless !env.abiCoderV1 do', 'admission', 'int16-tuple-nonpayable'),
    # #3095: under ABI coder v1 legacy cleans every return word that needs a check, so the view
    # and getter word route, the view tuple route and the `try` success clause admit only
    # `uint256`, `int256` and `bytes32` there.
    'import-interface-static-coder-v1-word': (IMPORT,
        'if env.abiCoderV1 && !isNonpayableCallback && !coderV1ReturnWordExact returnType then',
        'if false then', 'admission', 'uint16-coder-v1'),
    'import-interface-multi-coder-v1-word': (IMPORT,
        'if env.abiCoderV1 && !coderV1ReturnWordExact rTy then',
        'if false then', 'admission', 'narrow-tuple-coder-v1'),
    'import-interface-try-coder-v1-word': (IMPORT,
        'if (← get).abiCoderV1 && !coderV1ReturnWordExact returnType then',
        'if false then', 'admission', 'try-catch-uint16-coder-v1'),
    'import-interface-coder-v1-exact-word': (IMPORT,
        '  | some none => true\n  | _ => false',
        '  | some none => true\n  | _ => true', 'admission', 'bool-coder-v1'),
}


def environment(directory):
    env = dict(os.environ)
    env['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + env.get('PYTHONPATH', '')
    return env


def runtime(directory, output):
    argv = [sys.executable, '-m', 'solidity_differential.check_interface_static_call', '--single',
            '--transactions', '356', '--seed', '2512', '--shrink-attempts', '60', '--output', str(output)]
    result = subprocess.run(argv, cwd=directory, env=environment(directory), text=True,
                            capture_output=True, timeout=7200)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    report_path = output / 'campaign.json'
    if not report_path.exists():
        raise HarnessError(f'no differential report; tool failure is not detection: {output.with_suffix(".log")}')
    return result.returncode, json.loads(report_path.read_text())


def rejection(directory, case, output):
    argv = [sys.executable, '-m', 'solidity_differential.check_interface_static_call_rejections',
            '--only', case, '--output', str(output)]
    result = subprocess.run(argv, cwd=directory, env=environment(directory), text=True,
                            capture_output=True, timeout=1800)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    return result.returncode, result.stdout + result.stderr


def mutation_campaign(output, selected=None):
    root = Path.cwd()
    for name in selected or MUTANTS:
        relative, before, _, _, _ = MUTANTS[name]
        if (root / relative).read_text().count(before) != 1:
            raise HarnessError(f'{name}: mutation anchor must occur exactly once in {relative}')
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    for name in selected or MUTANTS:
        relative, before, after, kind, case = MUTANTS[name]
        directory = output / name
        snapshot(directory)
        try:
            modules = ['Compiler.SolidityImport.Import', 'Compiler.SolidityImport.StaticOracleMocks',
                       'Compiler.SolidityImport.SequenceRunner', 'Compiler.Codegen', 'Compiler.Yul.PrettyPrint']
            command(['lake', 'build', *modules], cwd=directory, timeout=3600, log=directory / 'baseline-build.log')
            if kind == 'runtime':
                code, baseline = runtime(directory, directory / '.lake/baseline')
                if code or baseline['divergences'] or not baseline['transactions']:
                    raise HarnessError(f'{name}: unmodified positive control failed')
            else:
                code, log = rejection(directory, case, directory / '.lake/baseline-rejection')
                if code:
                    raise HarnessError(f'{name}: unmodified located rejection failed\n{log[-2000:]}')
            source = directory / relative
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f'{name}: nonunique mutation anchor')
            source.write_text(text.replace(before, after))
            command(['lake', 'build', *modules], cwd=directory, timeout=3600, log=directory / 'build.log')
            if kind == 'runtime':
                campaign = directory / '.lake/mutated'
                code, report = runtime(directory, campaign)
                if code == 0 or not report['divergences']:
                    raise HarnessError(f'{name}: mutation survived')
                reduced = json.loads((campaign / 'reduced.json').read_text())
                if not reduced['deletion_minimal'] or not reduced['transactions'] or not reduced['signature']:
                    raise HarnessError(f'{name}: unexpected or unreproduced minimal witness: {reduced}')
                entry = {'witness': reduced, 'campaign': str(campaign)}
            else:
                code, log = rejection(directory, case, directory / '.lake/mutated-rejection')
                if code == 0 or f'{case}: expected exact located rejection' not in log:
                    raise HarnessError(f'{name}: guard removal escaped the {case} near-miss check')
                entry = {'kind': 'unsupported-admission', 'case': case}
        finally:
            release(directory)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                        'baselinePassed': True, 'path': relative, **entry})
        write_json(output / 'mutation-results.json', reports)
        print(f'{name}: detected', flush=True)
    return {'mutants': reports, 'divergences': []}


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    selected = None
    if args.only:
        selected = [name for name in MUTANTS if args.only in name]
        if not selected:
            raise HarnessError(f'no mutants matched --only {args.only}')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='interface-static-call-mutations-', dir='.lake')).resolve())
    result = mutation_campaign(output, selected)
    write_json(output / 'complete.json', {'exit': 0, 'selected': selected or list(MUTANTS),
                                          'results': result['mutants']})
    print(output)


if __name__ == '__main__':
    main()
