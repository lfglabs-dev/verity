"""Located near-miss rejections and positive controls for mutable & nested memory structs
and nested reverting guards in value-returning helpers (`Refs #3045`, `Refs #2736`).

Positive controls must elaborate, have `denoteCovered == true`, compile through
`CompilationModel.compile`, and leave an `.olean`. Rejections must fail with the exact
located `[solidity-import:unsupported]` diagnostic and leave no `.olean`.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

FIXTURE = Path('Contracts/SolidityImportSmoke/MutableNestedMemoryStructsRejections.sol')
POSITIVE_FIXTURE = Path('Contracts/SolidityImportSmoke/MutableNestedMemoryStructsOneSlot.sol')

# (case_name, fixture_path, contract_name, fn_sig, expected_diagnostic_or_none)
CASES = (
    ('pos-struct-ops', POSITIVE_FIXTURE, 'MutableNestedMemoryStructsOneSlot',
     'runStructOps(uint256)', None),
    ('pos-nested-guard', POSITIVE_FIXTURE, 'MutableNestedMemoryStructsOneSlot',
     'runNestedGuard(uint256,uint256,bool)', None),
    ('rej-reassigned-param', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectReassignedParam(uint256)',
     'Fixture.sol:32:34: VariableDeclaration: [solidity-import:unsupported] '
     'reassigned flat struct parameters are outside this slice'),
    ('rej-returned-param-alias', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectReturnedParamAlias(uint256)',
     'Fixture.sol:43:16: Identifier: [solidity-import:unsupported] '
     'returning a memory struct parameter (an alias) is outside this slice'),
    ('rej-mutated-escaped-substruct-alias', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectMutatedEscapedSubstructAlias(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-rebind-sub-while-inner-aliased', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectRebindSubWhileInnerAliased(uint256)',
     'Fixture.sol:69:9: MemberAccess: [solidity-import:unsupported] '
     'rebinding a nested struct member while an inner struct alias is live is outside this slice'),
    ('rej-dyn-nested-return', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectDynNestedReturn()',
     'Fixture.sol:20:9: VariableDeclaration: [solidity-import:unsupported] '
     'unsupported flat struct return member inner of type struct MutableNestedMemoryStructsRejections.DynInner'),
    ('rej-dyn-nested-uninit-local', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectDynNestedUninitLocal()',
     'Fixture.sol:20:9: VariableDeclaration: [solidity-import:unsupported] '
     'unsupported flat struct member type struct MutableNestedMemoryStructsRejections.DynInner'),
    ('rej-missing-return-path', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectMissingReturnPath(uint256,bool)',
     'Fixture.sol:94:9: IfStatement: [solidity-import:unsupported] '
     'inlined helper does not return on every path'),
    ('rej-self-alias-callee', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectSelfAliasCallee(uint256)',
     'Fixture.sol:123:17: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-dup-substruct-callee', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectDupSubstructCallee(uint256)',
     'Fixture.sol:133:18: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-two-helper-escape', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectTwoHelperEscape(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-single-field-wrapper-inner-alias', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectSingleFieldWrapperInnerAlias(uint256)',
     'Fixture.sol:156:9: MemberAccess: [solidity-import:unsupported] '
     'rebinding a nested struct member while an inner struct alias is live is outside this slice'),
    ('rej-aliased-while-bound', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectAliasedWhileBound(uint256)',
     'Fixture.sol:167:16: BinaryOperation: [solidity-import:unsupported] '
     'a while loop condition must test v != 0 or v > 0'),
    ('rej-named-return-substruct-alias', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectNamedReturnSubstructAlias(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-deep-ancestor-helper-write', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectDeepAncestorHelperWrite(uint256)',
     'Fixture.sol:200:52: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-array-elem-into-substruct', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectArrayElemIntoSubstruct(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-returned-mem-param-alias', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectReturnedMemParamAlias(PairCfg)',
     'Fixture.sol:43:16: Identifier: [solidity-import:unsupported] '
     'returning a memory struct parameter (an alias) is outside this slice'),
    ('rej-void-helper-substruct-rewrap', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectVoidHelperSubstructRewrap(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-expr-stmt-substruct-rewrap', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectExprStmtSubstructRewrap(uint256)',
     'Fixture.sol:227:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-yul-hash-after-substruct-mutate', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectYulHashAfterSubstructMutate(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-multi-ret-struct-before-mem-write', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectMultiRetStructBeforeMemWrite(uint256)',
     'Fixture.sol:270:17: Identifier: [solidity-import:unsupported] '
     'memory struct multi-return component before a memory-writing sibling is outside this slice'),
    ('rej-local-mem-param-alias-return', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectLocalMemParamAliasReturn(PairCfg)',
     'Fixture.sol:280:16: Identifier: [solidity-import:unsupported] '
     'returning a memory struct parameter (an alias) is outside this slice'),
    ('rej-using-for-trampoline-substruct-escape', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectUsingForTrampolineSubstructEscape(uint256)',
     'Fixture.sol:54:19: Identifier: [solidity-import:unsupported] '
     'memory struct local aliasing is outside this slice'),
    ('rej-mem-substruct-local-co-alias', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectMemSubstructLocalCoAlias(PairCfg)',
     'Fixture.sol:312:27: Identifier: [solidity-import:unsupported] '
     'returning one memory struct in two tuple components (an alias) is outside this slice'),
    ('rej-nested-map-mem-write-inner-key', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectNestedMapMemWriteInnerKey(uint256)',
     'Fixture.sol:327:35: FunctionCall: [solidity-import:unsupported] '
     'effectful inner mapping key requires outer key capture'),
    ('rej-while-cond-mutates-bound', FIXTURE, 'MutableNestedMemoryStructsRejections',
     'rejectWhileCondMutatesBound(uint256)',
     'Fixture.sol:340:16: BinaryOperation: [solidity-import:unsupported] '
     'a while loop condition must test v != 0 or v > 0'),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    lake_dir = root / '.lake'
    lake_dir.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='mutable-nested-memory-structs-rejections-', dir=lake_dir)))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, src_path, contract_name, fn_sig, expected in CASES:
        if args.only and args.only != name:
            continue
        directory = output / name
        directory.mkdir(parents=True, exist_ok=True)
        text = src_path.read_text()
        (directory / 'Fixture.sol').write_text(text)
        compile_guard = 'import Compiler.Codegen\n' if expected is None else ''
        compile_checks = (
            '#guard tested.report.functions.all (·.denoteCovered)\n'
            '#guard (Compiler.CompilationModel.compile tested.model [0x1] .osaka).isOk\n'
            if expected is None else ''
        )
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
{compile_guard}solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {contract_name}
  function {fn_sig}
{compile_checks}''')
        artifact = directory / 'Check.olean'
        result = subprocess.run(
            ['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
            cwd=root, text=True, capture_output=True, timeout=900,
        )
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise SystemExit(f'{name}: positive control failed\n{log}')
        else:
            if result.returncode == 0 or artifact.exists() or expected not in log:
                raise SystemExit(f'{name}: expected exact located rejection {expected!r}\n{log}')
        results.append({
            'case': name,
            'diagnostic': expected,
            'sourceSha256': hashlib.sha256(text.encode()).hexdigest(),
        })
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass mutable-nested-memory-structs-{name}', flush=True)
    print(f'mutable nested memory structs rejections passed ({len(results)} cases): {output}')


if __name__ == '__main__':
    main()
