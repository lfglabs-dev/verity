"""Near misses must fail in Solidity import, not in solc, parsing, or the test driver."""
from pathlib import Path
import subprocess
import tempfile


CASES = {
    'dynamic-extent': ('mstore(100, 128) pop(call(gas(), caller(), 0, 100, calldatasize(), 0, 0)) return(0, 0)', 'Yul mstore requires a fixed address'),
    'outside-window': ('mstore(100, 128) pop(call(gas(), caller(), 0, 101, 31, 0, 0)) return(0, 0)', 'Yul mstore requires a fixed address'),
    'unwritten-byte': ('mstore(100, 128) pop(call(gas(), caller(), 0, 100, 33, 0, 0)) return(0, 0)', 'Yul mstore requires a fixed address'),
    'other-source': ('calldatacopy(13, 1, calldatasize()) return(13, calldatasize())', 'Yul calldatacopy source offset must be calldatasize()'),
}


def main():
    root = Path.cwd()
    for name, (body, message) in CASES.items():
        with tempfile.TemporaryDirectory(dir=root / '.lake') as tmp:
            path = Path(tmp)
            (path / 'Test.sol').write_text('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n'
                f'contract Test {{ fallback() external payable {{ assembly {{ {body} }} }} }}\n')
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


if __name__ == '__main__':
    main()
