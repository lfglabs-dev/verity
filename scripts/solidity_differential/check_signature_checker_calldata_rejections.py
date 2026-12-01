"""Positive controls and located rejections for un-advanced free-memory-pointer ERC-1271
`calldatacopy` + `staticcall` inline-assembly blocks (#2920).

Each case is imported on its own. Positive controls (OZ 5.7.0 `isValidERC1271SignatureNowCalldata`
and OZ 5.0-5.5 variant) must elaborate and leave an olean; unsafe near-misses must fail with an
exact `Fixture.sol:line:column` diagnostic and leave no olean.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HEADER = '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface IERC1271 {
    function isValidSignature(bytes32 hash, bytes memory signature) external view returns (bytes4 magicValue);
}

contract C {
'''

FREE_PTR_MSG = 'Yul reads of the free-memory pointer may only restore it or place a bubbled revert'
MSTORE_MSG = 'Yul mstore requires a fixed address below 0x80'

CASES = [
    # Positive controls
    ('oz57-erc1271-calldata',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            mstore(add(add(ptr, 0x64), length), 0)
            length := shl(5, shr(5, add(length, 0x1F)))
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', None),
    ('oz50-erc1271-calldata',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            let length := signature.length
            mstore(ptr, hex"1626ba7e00000000000000000000000000000000000000000000000000000000")
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(and(success, eq(returndatasize(), 0x20)), eq(mload(0x00), hex"1626ba7e00000000000000000000000000000000000000000000000000000000"))
        }
    }
''', None),
    # Unsafe near-miss 1: `call` instead of `staticcall`
    ('call-instead-of-staticcall',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := call(gas(), signer, 0, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 2: arbitrary `calldatacopy` to fixed non-free-ptr address `0x80`
    ('fixed-address-0x80-calldatacopy',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        assembly ("memory-safe") {
            mstore(0x80, selector)
            mstore(0x84, hash)
            mstore(0xa4, 0x40)
            mstore(0xc4, length)
            calldatacopy(0xe4, signature.offset, length)
            let success := staticcall(gas(), signer, 0x80, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', ('mstore(0x80, selector)', 'YulFunctionCall', MSTORE_MSG)),
    # Unsafe near-miss 3: unguarded `mload(0x00)` (no `returndatasize() >= 32` check)
    ('unguarded-mload-zero',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, eq(mload(0x00), selector))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 4: rounding `length` up WITHOUT zeroing the trailing word
    ('rounded-without-trailing-zero',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            length := shl(5, shr(5, add(length, 0x1F)))
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 5: reading un-advanced buffer after an intervening allocation
    ('read-unadvanced-ptr-after-alloc',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        uint256 savedPtr;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            savedPtr := ptr
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
        bytes memory overwrite = abi.encode(hash, length);
        assembly ("memory-safe") {
            result := eq(mload(savedPtr), mload(overwrite))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 6: `length` mutated in Solidity before assembly (could wrap `ptr + length`)
    ('reassigned-length-before-asm',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        length = length + 1;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 7: gap in prefix `mstore`s before `calldatacopy` (unwritten memory read)
    ('prefix-mstore-gap',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 8: transitive alias of a mutated `signature.length` local
    ('transitive-mutated-length-alias',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 a = signature.length;
        a = 1000;
        uint256 b = a;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), b)
            calldatacopy(add(ptr, 0x64), signature.offset, b)
            let success := staticcall(gas(), signer, ptr, add(b, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
    # Unsafe near-miss 9: loop re-entry with in-place `length` round-up of a loop-outer local
    ('loop-reentry-inplace-length',
     '''    function f(address signer, bytes32 hash, bytes calldata signature) external view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;
        for (uint256 i = 0; i < 2; i++) {
            assembly ("memory-safe") {
                let ptr := mload(0x40)
                mstore(ptr, selector)
                mstore(add(ptr, 0x04), hash)
                mstore(add(ptr, 0x24), 0x40)
                mstore(add(ptr, 0x44), length)
                calldatacopy(add(ptr, 0x64), signature.offset, length)
                mstore(add(add(ptr, 0x64), length), 0)
                length := shl(5, shr(5, add(length, 0x1F)))
                let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
                result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
            }
        }
    }
''', ('mload(0x40)', 'YulFunctionCall', FREE_PTR_MSG)),
]


def location(text, marker):
    start = text.index(marker)
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    workspace = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='sigchecker-rejections-', dir=workspace / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, body, expected in CASES:
        if args.only and args.only != name:
            continue
        text = HEADER + body + '}\n'
        directory = output / name
        directory.mkdir()
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function f(address,bytes32,bytes)
''')
        olean = directory / 'Check.olean'
        proc = subprocess.run(
            ['lake', 'env', 'lean', '-o', str(olean), str(driver)],
            capture_output=True, text=True,
        )
        combined = proc.stdout + proc.stderr
        if expected is None:
            if proc.returncode != 0 or not olean.exists():
                raise SystemExit(f'{name}: positive control failed:\n{combined}')
            results.append({'case': name, 'kind': 'positive', 'ok': True})
        else:
            marker, construct, message = expected
            line, col = location(text, marker)
            prefix = f'Fixture.sol:{line}:{col}: {construct}: [solidity-import:unsupported] {message}'
            if proc.returncode == 0 or olean.exists():
                raise SystemExit(f'{name}: expected exact located rejection')
            if prefix not in combined:
                raise SystemExit(
                    f'{name}: diagnostic mismatch.\nExpected: {prefix}\nGot:\n{combined}'
                )
            results.append({'case': name, 'kind': 'rejection', 'ok': True, 'location': f'{line}:{col}'})
    (output / 'summary.json').write_text(json.dumps({'results': results}, indent=2) + '\n')
    print(f'PASS: {len(results)} signature-checker rejection/control checks passed ({output})')


if __name__ == '__main__':
    main()
