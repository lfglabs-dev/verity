"""Reject unsupported context near misses with located importer diagnostics.

A `payable` root reading `msg.value` (or returning a constant) is no near miss any more: solc's
`stateMutability` sets the imported root's `isPayable`, so the two payable cases are positive
controls that must import and import *payable* (the importer used to reject them, "payable entry
points require value-transfer semantics", in a contract without state variables). The payable
shape that stays rejected, a payable self-delegatecall caller, is pinned by
`SelfDelegateAndRawSlotEip712Checks` and the `import-payable-root-self-delegatecall-guard` mutant."""
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    root = Path.cwd()
    output = Path(tempfile.mkdtemp(prefix='environment-rejections-', dir=root / '.lake'))
    cases = [
        ('shadow-msg', 'uint256', 'msg.sender', 'pure', None),
        ('shadow-block', 'uint256', 'block.number', 'pure', None),
        ('sender', 'address', 'msg.sender', 'view', None),
        ('this', 'address', 'address(this)', 'view', None),
        ('number', 'uint256', 'block.number', 'view', None),
        ('chainid', 'uint256', 'block.chainid', 'view', None),
        ('timestamp', 'uint256', 'block.timestamp', 'view', None),
        ('value', 'uint256', 'msg.value', 'payable', None),
        ('payable-constant', 'uint256', '1', 'payable', None),
        ('basefee', 'uint256', 'block.basefee', 'view', None),
        ('prevrandao', 'uint256', 'block.prevrandao', 'view', 'unsupported block context member prevrandao'),
        ('coinbase', 'address', 'block.coinbase', 'view', 'unsupported block context member coinbase'),
        ('origin', 'address', 'tx.origin', 'view', None),
        ('signature', 'bytes4', 'msg.sig', 'view', None),
        ('data', 'uint256', 'msg.data.length', 'view', None),
        ('gasprice', 'uint256', 'tx.gasprice', 'view', None),
        # `msg.data` is a byte buffer (lowerEncodedBytes, since typed calls without return values), so indexing it imports.
        ('data-slice', 'uint256', 'uint256(uint8(msg.data[0]))', 'view', None),
    ]
    for name, ty, expr, mutability, expected in cases:
        directory = output / name
        directory.mkdir()
        (directory / 'Fixture.sol').write_text(f'''pragma solidity 0.8.34;
contract C {{
 function checked() external {mutability} returns ({ty}) {{
  return {expr};
 }}
}}
''')
        signature = 'checked()'
        if name.startswith('shadow-'):
            binding = name.removeprefix('shadow-')
            source = (directory / 'Fixture.sol').read_text()
            source = source.replace('contract C {',
                                    'contract C { struct Context { uint256 sender; uint256 number; }')
            source = source.replace('function checked()', f'function checked(Context calldata {binding})')
            (directory / 'Fixture.sol').write_text(source)
            signature = 'checked(Context)'
        driver = directory / 'Check.lean' 
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function {signature}
''')
        if mutability == 'payable':
            source = (directory / 'Fixture.sol').read_text()
            source = source.replace('contract C {',
                'contract C { function safe() external pure returns (uint256) { return 1; }')
            (directory / 'Fixture.sol').write_text(source)
            driver.write_text(driver.read_text().replace('  function checked()',
                '  function safe()\n  function checked()') +
                '\n#guard tested.model.functions.map (fun f => (f.name, f.isPayable)) ==\n'
                '  [("safe", false), ("checked", true)]\n')
        artifact = directory / 'Check.olean' 
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True, timeout=120)
        text = result.stdout + result.stderr
        (directory / 'check.log').write_text(text)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise RuntimeError(f'{name}: positive control failed\n{text}')
        elif (result.returncode == 0 or artifact.exists() or expected not in text or
              not re.search(r'Fixture\.sol:\d+:\d+:', text)):
            raise RuntimeError(f'{name}: expected located importer rejection {expected!r}\n{text}')
        print(f'pass environment-{name}', flush=True)
    yul_cases = [
        ('yul-basefee', 'view', 'r := basefee()', 'osaka', True, None, ''),
        ('yul-gasprice', 'view', 'r := gasprice()', 'osaka', True, None, ''),
        ('yul-basefee-legacy', 'view', 'r := basefee()', 'osaka', False, None, ''),
        ('yul-gasprice-legacy', 'view', 'r := gasprice()', 'osaka', False, None, ''),
        ('yul-basefee-london', 'view', 'r := basefee()', 'london', True, None, ''),
        ('yul-gasprice-berlin', 'view', 'r := gasprice()', 'berlin', False, None, ''),
        ('yul-basefee-berlin-rejected', 'view', 'r := basefee()', 'berlin', True,
         'only available for London-compatible VMs', ''),
        ('yul-basefee-istanbul-rejected', 'view', 'r := basefee()', 'istanbul', False,
         'only available for London-compatible VMs', ''),
        ('yul-basefee-berlin-userfn', 'pure',
         'function basefee() -> x { x := 42 } r := basefee()', 'berlin', True, None,
         '\nopen Compiler.CompilationModel.Denote Verity.Core in\n'
         '#guard match tested.model.functions with\n'
         '  | fn :: _ => (denoteFunction ⟨fun _ _ => 0, fun _ _ _ => 0⟩ tested.model fn\n'
         '      { sender := 0, functionSelector := 0, args := [] }\n'
         '      { Verity.defaultState with baseFee := Uint256.ofNat 99 }).returnWords == [42]\n'
         '  | [] => false\n'),
        ('yul-basefee-berlin-calldataload-userfn-rejected', 'pure',
         'function basefee() -> x { x := 0 } r := calldataload(basefee())', 'berlin', True,
         'unsupported Yul builtin basefee', ''),
        ('yul-basefee-arity-rejected', 'view', 'r := basefee(1)', 'osaka', True,
         'expects 0 arguments', ''),
        ('yul-gasprice-arity-rejected', 'view', 'r := gasprice(1)', 'osaka', True,
         'expects 0 arguments', ''),
        ('yul-coinbase-rejected', 'view', 'r := coinbase()', 'osaka', True,
         'unsupported Yul builtin coinbase', ''),
        ('yul-blobbasefee-rejected', 'view', 'r := blobbasefee()', 'osaka', True,
         'unsupported Yul builtin blobbasefee', ''),
    ]
    for name, mutability, body, evm, via_ir, expected, trailer in yul_cases:
        directory = output / name
        directory.mkdir()
        (directory / 'Fixture.sol').write_text(
            f'pragma solidity 0.8.34;\ncontract C {{\n'
            f' function checked() external {mutability} returns (uint256 r) {{\n'
            f'  assembly ("memory-safe") {{ {body} }}\n }}\n}}\n')
        driver = directory / 'Check.lean'
        driver.write_text(
            f'import Compiler.SolidityImport.Import\n'
            f'solidity_import tested from "{directory}" entry "Fixture.sol"\n'
            f'  using {{ evmVersion := "{evm}", viaIR := {str(via_ir).lower()}, '
            f'optimizerRuns := some 466, bytecodeHash := "none" }}\n'
            f'  contract C\n  function checked()\n{trailer}')
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True, timeout=120)
        text = result.stdout + result.stderr
        (directory / 'check.log').write_text(text)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise RuntimeError(f'{name}: positive control failed\n{text}')
        elif (result.returncode == 0 or artifact.exists() or expected not in text or
              not re.search(r'Fixture\.sol:\d+:\d+:', text)):
            raise RuntimeError(f'{name}: expected located rejection {expected!r}\n{text}')
        print(f'pass environment-{name}', flush=True)
    print(output)


if __name__ == '__main__':
    main()
