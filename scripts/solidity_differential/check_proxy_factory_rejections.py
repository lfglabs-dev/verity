"""Located near-miss rejections and positive controls for dynamic-struct `abi.encodeCall`,
`type(C).creationCode`, OpenZeppelin 5.5 `Create2.computeAddress`, and `Create2.deploy` (#2917, #2919).

Each case is imported on its own. Positive controls must elaborate and leave an `.olean`;
near-miss cases must fail closed without leaving an `.olean`, either at the exact
`Fixture.sol:line:column` position of `[solidity-import:unsupported]` or (for Solidity
type-system errors such as abstract/interface `creationCode` and `abi.encodeCall`
arity/type mismatches) at `solc: TypeError:`.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'unlinked': 'type(UnlinkedChild).creationCode with unlinked library placeholders is unsupported',
    'library-creation-code': 'type(ExtLib).creationCode requires a contract type',
    'runtime-code': 'hash input must be a supported ABI encoding',
    'reassigned-template': 'create2 initcode must start with a checked deployment-prefix literal',
    'encoded-byte-local-index-write': 'encoded byte locals are limited to hash and packed encoding operands',
    'bytes-struct-inline-assembly': 'inline assembly in a closure that uses a bytes-member memory struct is outside this slice',
    'nonzero-value': 'create2 with a nonzero or computed value is unsupported',
    'corrupted-fmp': 'keccak256 requires scratch-space words 0x00..0x3f to be written in the same Yul block',
    'storage-struct-arg': 'unsupported ABI encoding argument type struct ITarget.Config storage ref',
    'fixed-array-struct': 'unsupported ABI encoding argument type struct ITarget.BadConfig',
    'beside-fixed-array': 'abi.encodeCall parameter type uint256[2] beside a bytes parameter is outside this slice',
}

COMMON = '''interface ITarget {
    enum Mode {
        Alpha,
        Beta,
        Gamma
    }

    struct StaticMeta {
        Mode mode;
        uint256 cap;
    }

    struct Config {
        address asset;
        string name;
        string symbol;
    }

    struct BadConfig {
        uint256[2] pair;
        string name;
    }

    function init(address auth, Config calldata cfg) external;
    function initStaticEnum(StaticMeta calldata meta, string calldata tag) external;
    function initBad(address auth, BadConfig calldata cfg, string calldata tag) external;
    function initFixedBeside(uint256[2] calldata pair, string calldata tag) external;
}

contract ConcreteChild {
    uint256 public immutable tag;
    constructor(uint256 tag_) {
        tag = tag_;
    }
}

contract PlainChild {
    uint256 public stored;
}
'''

# (name, extra_decls, contract_members, signature, fn_header, fn_body, expected)
# expected:
#   None -> positive control
#   ('located', marker, occurrence, construct, message_key) -> exact [solidity-import:unsupported]
#   ('solc', substring) -> solc TypeError fail-closed rejection
CASES = [
    (
        'positive-predict-and-encode-call',
        '',
        '',
        'run(address,«ITarget.Config»,bytes32)',
        'function run(address auth, ITarget.Config calldata cfg, bytes32 salt) external view returns (address addr)',
        '''bytes memory initData = abi.encodeCall(ITarget.init, (auth, cfg));
        bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1), initData));
        bytes32 bytecodeHash = keccak256(code);
        address deployer = address(this);
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(add(ptr, 0x40), bytecodeHash)
            mstore(add(ptr, 0x20), salt)
            mstore(ptr, deployer)
            let start := add(ptr, 0x0b)
            mstore8(start, 0xff)
            addr := and(keccak256(start, 0x55), 0xffffffffffffffffffffffffffffffffffffffff)
        }''',
        None,
    ),
    (
        'positive-create2-deploy-zero-param',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        'mapping(address => bool) private _seen;',
        'run(address,«ITarget.Config»,bytes32)',
        'function run(address auth, ITarget.Config calldata cfg, bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(
            type(ConcreteChild).creationCode,
            abi.encode(uint256(1), abi.encodeCall(ITarget.init, (auth, cfg)))
        );
        addr = Helper.deploy(0, salt, code);
        _seen[addr] = true;''',
        None,
    ),
    (
        'unlinked-library-placeholder',
        '''library ExtLib {
    function compute(uint256 x) external pure returns (uint256) {
        return x + 1;
    }
}
contract UnlinkedChild {
    uint256 public v;
    constructor() {
        v = ExtLib.compute(1);
    }
}''',
        '',
        'run()',
        'function run() external pure returns (bytes32)',
        'return keccak256(type(UnlinkedChild).creationCode);',
        ('located', 'type(UnlinkedChild).creationCode', 0, 'MemberAccess', 'unlinked'),
    ),
    (
        'abstract-contract-creation-code',
        '''abstract contract AbstractChild {
    function missing() external virtual returns (uint256);
}''',
        '',
        'run()',
        'function run() external pure returns (bytes32)',
        'return keccak256(type(AbstractChild).creationCode);',
        ('solc', 'Member "creationCode" not found or not visible'),
    ),
    (
        'interface-creation-code',
        '',
        '',
        'run()',
        'function run() external pure returns (bytes32)',
        'return keccak256(type(ITarget).creationCode);',
        ('solc', 'Member "creationCode" not found or not visible'),
    ),
    (
        'library-creation-code',
        '''library ExtLib {
    function id(uint256 x) external pure returns (uint256) {
        return x;
    }
}''',
        '',
        'run()',
        'function run() external pure returns (bytes32)',
        'return keccak256(type(ExtLib).creationCode);',
        ('located', 'ExtLib', 1, 'Identifier', 'library-creation-code'),
    ),
    (
        'runtime-code-unsupported',
        '',
        '',
        'run()',
        'function run() external pure returns (bytes32)',
        'return keccak256(type(PlainChild).runtimeCode);',
        ('located', 'type(PlainChild).runtimeCode', 0, 'MemberAccess', 'runtime-code'),
    ),
    (
        'reassigned-creation-code-buffer',
        '',
        '',
        'run(bytes32)',
        'function run(bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        code = abi.encode(salt);
        assembly {
            addr := create2(0, add(code, 0x20), mload(code), salt)
        }''',
        ('located', 'add(code, 0x20)', 0, 'YulFunctionCall', 'reassigned-template'),
    ),
    (
        'clobbered-creation-code-helper-mcopy',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        '',
        'run(bytes32)',
        'function run(bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        bytes memory aliasCode = code;
        bytes memory scratch = new bytes(32);
        assembly ("memory-safe") {
            mcopy(add(aliasCode, 0x20), add(scratch, 0x20), 0x20)
        }
        addr = Helper.deploy(0, salt, code);''',
        ('located', 'add(bytecode, 0x20)', 0, 'YulFunctionCall', 'reassigned-template'),
    ),
    (
        'clobbered-creation-code-loop-mcopy',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        '',
        'run()',
        'function run() external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        bytes memory scratch = new bytes(32);
        for (uint256 i = 0; i < 2; ++i) {
            addr = Helper.deploy(0, bytes32(i), code);
            assembly ("memory-safe") {
                mcopy(add(code, 0x20), add(scratch, 0x20), 0x20)
            }
        }''',
        ('located', 'add(bytecode, 0x20)', 0, 'YulFunctionCall', 'reassigned-template'),
    ),
    (
        'clobbered-creation-code-yul-call-output',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        '',
        'run(address,bytes32)',
        'function run(address target, bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        uint256 ok;
        assembly ("memory-safe") {
            ok := staticcall(gas(), target, 0, 0, add(code, 0x20), mload(code))
        }
        if (ok == 0) {
            return address(0);
        }
        addr = Helper.deploy(0, salt, code);''',
        ('located', 'add(bytecode, 0x20)', 0, 'YulFunctionCall', 'reassigned-template'),
    ),
    (
        'clobbered-creation-code-index-write',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        '',
        'run(bytes32)',
        'function run(bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        code[0] = 0x00;
        addr = Helper.deploy(0, salt, code);''',
        ('located', 'code[0] = 0x00', 0, 'Identifier', 'encoded-byte-local-index-write'),
    ),
    (
        'clobbered-creation-code-bytes-struct-alias',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        '''struct BytesBox {
        bytes data;
    }''',
        'run(bytes32)',
        'function run(bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        BytesBox memory box = BytesBox({data: code});
        box.data[0] = bytes1(0xfe);
        addr = Helper.deploy(0, salt, code);''',
        ('located', 'assembly ("memory-safe")', 0, 'InlineAssembly', 'bytes-struct-inline-assembly'),
    ),
    (
        'nonzero-amount-helper-create2',
        '''library Helper {
    function deploy(uint256 amount, bytes32 salt, bytes memory bytecode) internal returns (address addr) {
        assembly ("memory-safe") {
            addr := create2(amount, add(bytecode, 0x20), mload(bytecode), salt)
        }
    }
}''',
        '',
        'run(bytes32)',
        'function run(bytes32 salt) external returns (address addr)',
        '''bytes memory code = bytes.concat(type(ConcreteChild).creationCode, abi.encode(uint256(1)));
        addr = Helper.deploy(1, salt, code);''',
        ('located', 'amount, add(bytecode', 0, 'YulIdentifier', 'nonzero-value'),
    ),
    (
        'unguarded-fmp-0x40-corruption',
        '',
        '',
        'run(bytes32,bytes32)',
        'function run(bytes32 salt, bytes32 bytecodeHash) external view returns (address addr)',
        '''address deployer = address(this);
        assembly {
            mstore(0x00, or(shl(88, 0xff), deployer))
            mstore(0x20, salt)
            mstore(0x40, bytecodeHash)
            addr := and(keccak256(0x0b, 0x55), 0xffffffffffffffffffffffffffffffffffffffff)
        }''',
        ('located', 'keccak256(0x0b, 0x55)', 0, 'YulFunctionCall', 'corrupted-fmp'),
    ),
    (
        'encode-call-storage-dynamic-struct',
        '',
        'ITarget.Config private _storedCfg;',
        'run(address)',
        'function run(address auth) external view returns (bytes32)',
        'return keccak256(abi.encodeCall(ITarget.init, (auth, _storedCfg)));',
        ('located', '_storedCfg', 1, 'Identifier', 'storage-struct-arg'),
    ),
    (
        'positive-encode-call-enum-static-struct-beside-string',
        '',
        '',
        'run(«ITarget.Mode»,uint256,string)',
        'function run(ITarget.Mode mode, uint256 cap, string calldata tag) external pure returns (bytes32)',
        '''ITarget.StaticMeta memory meta = ITarget.StaticMeta(mode, cap);
        return keccak256(abi.encodeCall(ITarget.initStaticEnum, (meta, tag)));''',
        None,
    ),
    (
        'encode-call-unsupported-struct-layout',
        '',
        '',
        'run(address,string)',
        'function run(address auth, string calldata tag) external pure returns (bytes32)',
        '''uint256[2] memory pair;
        return keccak256(abi.encodeCall(ITarget.initBad, (auth, ITarget.BadConfig(pair, "x"), tag)));''',
        ('located', 'BadConfig calldata cfg', 0, 'VariableDeclaration', 'fixed-array-struct'),
    ),
    (
        'encode-call-fixed-array-beside-string',
        '',
        '',
        'run(string)',
        'function run(string calldata tag) external pure returns (bytes32)',
        '''uint256[2] memory pair;
        return keccak256(abi.encodeCall(ITarget.initFixedBeside, (pair, tag)));''',
        ('located', 'pair, tag)', 0, 'Identifier', 'beside-fixed-array'),
    ),
    (
        'encode-call-arity-mismatch',
        '',
        '',
        'run(«ITarget.Config»)',
        'function run(ITarget.Config calldata cfg) external pure returns (bytes32)',
        'return keccak256(abi.encodeCall(ITarget.init, (cfg)));',
        ('solc', 'Expected a tuple with 2 components'),
    ),
    (
        'encode-call-type-mismatch',
        '',
        '',
        'run(uint256,«ITarget.Config»)',
        'function run(uint256 wrongAuth, ITarget.Config calldata cfg) external pure returns (bytes32)',
        'return keccak256(abi.encodeCall(ITarget.init, (wrongAuth, cfg)));',
        ('solc', 'Cannot implicitly convert component at position 0'),
    ),
]


def build_source(extra_decls, members, fn_header, fn_body):
    return (
        '// SPDX-License-Identifier: MIT\n'
        'pragma solidity ^0.8.34;\n\n'
        f'{COMMON}\n'
        f'{extra_decls}\n'
        f'contract C {{\n'
        f'    {members}\n'
        f'    {fn_header} {{\n'
        f'        {fn_body}\n'
        f'    }}\n'
        f'}}\n'
    )


def location(text, marker, occurrence):
    start = -1
    for _ in range(occurrence + 1):
        start = text.index(marker, start + 1)
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='proxy-factory-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, extra_decls, members, signature, fn_header, fn_body, expected in CASES:
        if args.only and args.only not in name:
            continue
        directory = output / name
        directory.mkdir(parents=True, exist_ok=True)
        text = build_source(extra_decls, members, fn_header, fn_body)
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        driver.write_text(
            'import Compiler.SolidityImport.Import\n'
            f'solidity_import tested from "{directory}" entry "Fixture.sol"\n'
            '  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }\n'
            '  contract C\n'
            f'  function {signature}\n'
        )
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True, timeout=300)
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise SystemExit(f'{name}: positive control failed\n{log}')
            diagnostic = None
        elif expected[0] == 'located':
            _, marker, occurrence, construct, key = expected
            line, column = location(text, marker, occurrence)
            diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                          f'[solidity-import:unsupported] {MESSAGES[key]}')
            if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        elif expected[0] == 'solc':
            _, substring = expected
            diagnostic = substring
            if result.returncode == 0 or artifact.exists() or substring not in log:
                raise SystemExit(f'{name}: expected solc rejection {substring!r}\n{log}')
        else:
            raise ValueError(f'unknown expectation {expected}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass proxy-factory-{name}', flush=True)
    print(f'proxy-factory rejections passed: {output}')


if __name__ == '__main__':
    main()
