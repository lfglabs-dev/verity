"""Near misses must fail in Solidity import, not in solc, parsing, or the test driver."""
import argparse
from pathlib import Path
import subprocess
import tempfile


CASES = {
    'dynamic-extent': ('mstore(100, 128) pop(call(gas(), caller(), 0, 100, calldatasize(), 0, 0)) return(0, 0)', 'Yul mstore requires a fixed address'),
    'outside-window': ('mstore(100, 128) pop(call(gas(), caller(), 0, 101, 31, 0, 0)) return(0, 0)', 'Yul mstore requires a fixed address'),
    'unwritten-byte': ('mstore(100, 128) pop(call(gas(), caller(), 0, 100, 33, 0, 0)) return(0, 0)', 'Yul mstore requires a fixed address'),
    'other-source': ('calldatacopy(13, 1, calldatasize()) return(13, calldatasize())', 'Yul calldatacopy source offset must be calldatasize()'),
    # One-byte gap: the zero word starts at tail + n + 1, not tail + n.
    # A non-word-aligned n leaves the first padding byte in the call input unwritten.
    'shifted-tail-pad': ('''
        let n := sub(calldatasize(), 64)
        mstore(0, 0x1234567800000000000000000000000000000000000000000000000000000000)
        mstore(4, address())
        mstore(36, caller())
        mstore(68, callvalue())
        mstore(100, 128)
        mstore(132, n)
        calldatacopy(164, 0, n)
        mstore(add(165, n), 0)
        let ok := call(gas(), caller(), callvalue(), 0, add(164, and(add(n, 31), not(31))), 0, 0)
        returndatacopy(0, 0, returndatasize())
        switch ok
        case 0 { revert(0, returndatasize()) }
        default { return(64, sub(returndatasize(), 64)) }
    ''', 'Yul mstore requires a fixed address'),
    'mismatched-delegate-input': ('''
        calldatacopy(0, 0, calldatasize())
        let ok := delegatecall(gas(), target, 1, calldatasize(), 0, 0)
        returndatacopy(0, 0, returndatasize())
        switch ok
        case 0 { revert(0, returndatasize()) }
        default { return(0, returndatasize()) }
    ''', 'Yul calldatacopy source offset must be calldatasize()'),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = args.output if args.output is not None else root / '.lake' / 'terminal-input-window'
    output.mkdir(parents=True, exist_ok=True)
    for name, (body, message) in CASES.items():
        with tempfile.TemporaryDirectory(dir=root / '.lake') as tmp:
            path = Path(tmp)
            if name == 'mismatched-delegate-input':
                # Exercise the private-helper path, not the pre-existing root-tail matcher.
                entry = ('fallback() external payable { forward(address(17)); revert(); } '
                         f'function forward(address target) private {{ assembly {{ {body} }} }}')
            else:
                entry = f'fallback() external payable {{ assembly {{ {body} }} }}'
            (path / 'Test.sol').write_text('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n'
                f'contract Test {{ {entry} }}\n')
            driver = path / 'Test.lean'
            driver.write_text('import Compiler.SolidityImport.Import\n'
                f'solidity_import checked from "{path}" entry "Test.sol"\n'
                '  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }\n'
                '  contract Test\n')
            run = subprocess.run(['lake', 'env', 'lean', str(driver)], text=True,
                                 capture_output=True, timeout=180, cwd=root)
            log = run.stdout + run.stderr
            if not (run.returncode and 'Test.sol:' in log and '[solidity-import:unsupported]' in log
                    and message in log):
                raise SystemExit(f'{name}: missing located refusal {message!r}\n{log}')
            print(f'{name}: rejected')

    # Unlike a syntax near miss, a short physical frame must import successfully and
    # halt at runtime. Replay the imported-body controls, not a second Solidity fixture.
    subprocess.run(['lake', 'env', 'lean', 'Contracts/SolidityImportSmoke/PaddedCalldataInputChecks.lean'],
                   check=True, timeout=180, cwd=root)
    print('short-frame: halted before the call')
    print(f'terminal input window rejections passed: {output}')


if __name__ == '__main__':
    main()
