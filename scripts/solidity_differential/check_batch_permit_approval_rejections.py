"""Located near-miss rejections for batch permit approval forwarding and packed dynamic arrays.

Verifies fail-closed located diagnostics for unsupported near-misses:
1. Forwarding a decoded `S[] memory` root parameter to an `S[] memory` parameter (`memory struct arrays require a struct whose members are unsigned scalars, address, bool or bytes32`);
2. Reassigning a forwarded `S[] calldata` parameter (`reassigned calldata struct array parameter is outside this slice`);
3. Reassigning a forwarded `S calldata` dynamic struct-array element parameter (`reassigned calldata struct parameter is outside this slice`);
4. Converting a dynamic struct-array element `S calldata` to `S memory` (`calldata-to-memory conversion of a dynamic struct-array element is outside this slice`);
5. `abi.encodePacked(uint8[] memory)` (`abi.encodePacked of uint8[] memory is outside this slice`);
6. `abi.encodePacked(bytes32[] memory, mutatingSibling)` (`memory bytes/string ABI encoding argument before a memory-writing sibling is unsupported`);
7. Multi-argument helper call with a stateful argument beside a memory-array sibling (`stateful helper call arguments require explicit evaluation-order support`).
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from .engine import WORKSPACE, HarnessError, write_json

CASES = [
    (
        'struct-array-memory-to-memory',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    struct Item { uint256 a; bytes data; }
    function entry(Item[] memory items) external pure returns (uint256) {
        return _takeMem(items);
    }
    function _takeMem(Item[] memory items) private pure returns (uint256) {
        return items.length;
    }
}
''',
        'function entry(«Item[]»)',
        '[solidity-import:unsupported] memory struct arrays require a struct whose members are unsigned scalars, address, bool or bytes32',
    ),
    (
        'reassigned-calldata-struct-array-param',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    struct Item { uint256 a; bytes data; }
    function entry(Item[] calldata a, Item[] calldata b) external pure returns (uint256) {
        return _reassign(a, b);
    }
    function _reassign(Item[] calldata a, Item[] calldata b) private pure returns (uint256) {
        a = b;
        return a.length;
    }
}
''',
        'function entry(«Item[]», «Item[]»)',
        '[solidity-import:unsupported] reassigned calldata struct array parameter is outside this slice',
    ),
    (
        'reassigned-calldata-struct-elem-param',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    struct Item { uint256 a; bytes data; }
    function entry(Item[] calldata items) external pure returns (uint256) {
        return _reassignElem(items[0], items[1]);
    }
    function _reassignElem(Item calldata x, Item calldata y) private pure returns (uint256) {
        x = y;
        return x.a;
    }
}
''',
        'function entry(«Item[]»)',
        '[solidity-import:unsupported] reassigned calldata struct parameter is outside this slice',
    ),
    (
        'dynamic-struct-elem-calldata-to-memory',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    struct Item { uint256 a; bytes data; }
    function entry(Item[] calldata items) external pure returns (uint256) {
        return _takeElemMem(items[0]);
    }
    function _takeElemMem(Item memory x) private pure returns (uint256) {
        return x.a;
    }
}
''',
        'function entry(«Item[]»)',
        '[solidity-import:unsupported] calldata-to-memory conversion of a dynamic struct-array element is outside this slice',
    ),
    (
        'encode-packed-uint8-array',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    function entry(uint256 n) external pure returns (bytes32) {
        uint8[] memory xs = new uint8[](n);
        return keccak256(abi.encodePacked(xs));
    }
}
''',
        'function entry(uint256)',
        '[solidity-import:unsupported] abi.encodePacked of uint8[] memory is outside this slice',
    ),
    (
        'encode-packed-bytes32-array-before-memory-write',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    function _mutate(bytes32[] memory xs) private pure returns (uint256) {
        xs[0] = bytes32(uint256(99));
        return 1;
    }
    function entry() external pure returns (bytes32) {
        bytes32[] memory xs = new bytes32[](1);
        return keccak256(abi.encodePacked(xs, _mutate(xs)));
    }
}
''',
        'function entry()',
        '[solidity-import:unsupported] memory bytes/string ABI encoding argument before a memory-writing sibling is unsupported',
    ),
    (
        'stateful-helper-arg-beside-memory-array',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    uint256 public counter;
    function _bump() private returns (uint256) {
        counter += 1;
        return counter;
    }
    function _combine(bytes32[] memory xs, uint256 b) private pure returns (uint256) {
        return xs.length + b;
    }
    function entry(uint256 n) external returns (uint256) {
        bytes32[] memory xs = new bytes32[](n);
        return _combine(xs, _bump());
    }
}
''',
        'function entry(uint256)',
        '[solidity-import:unsupported] stateful helper call arguments require explicit evaluation-order support',
    ),
    (
        'reordered-named-custom-error-args',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    struct Cluster { uint256 debtId; }
    Cluster internal cluster;
    error Mismatch(uint256 clusterDebtId, uint256 debtId);
    function entry(uint256 id) external view {
        require(id == cluster.debtId, Mismatch({debtId: id, clusterDebtId: cluster.debtId}));
    }
}
''',
        'function entry(uint256)',
        '[solidity-import:unsupported] named custom-error arguments are unsupported',
    ),
    (
        'reordered-named-checked-event-args',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RejectFixture {
    event Synced(uint256 principal, uint256 outstanding);
    function entry(uint256 p, uint256 i, uint256 paid) external {
        emit Synced({outstanding: i - paid, principal: p + i});
    }
}
''',
        'function entry(uint256,uint256,uint256)',
        '[solidity-import:unsupported] named event arguments are unsupported',
    ),
    (
        'reordered-named-nested-stateful-call',
        '''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
library DigestLib {
    function combine(bytes32 domain, bytes32 bodyHash) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked(hex"1901", domain, bodyHash));
    }
}
contract RejectFixture {
    mapping(address => uint256) internal nonces;
    bytes32 internal constant TH = keccak256("T(bytes32,uint256,uint256)");
    function _useNonce(address actor) internal returns (uint256 cur) {
        unchecked { cur = nonces[actor]++; }
    }
    function entry(bytes32 dom, bytes32 items, address actor, uint256 dl) external returns (bytes32) {
        return DigestLib.combine({
            bodyHash: keccak256(abi.encode(TH, items, _useNonce(actor), dl)),
            domain: dom
        });
    }
}
''',
        'function entry(bytes32,bytes32,address,uint256)',
        '[solidity-import:unsupported] named call arguments are outside this slice',
    ),
]


def run_case(base_dir, name, source, root_decl, expected_substring):
    case_dir = base_dir / name
    case_dir.mkdir(parents=True, exist_ok=True)
    (case_dir / 'Fixture.sol').write_text(source)
    driver = case_dir / 'Reject.lean'
    driver.write_text(f'''import Compiler.SolidityImport.Import

solidity_import rejected from "{case_dir}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract RejectFixture
  {root_decl}
''')
    proc = subprocess.run(
        ['lake', 'env', 'lean', str(driver)],
        cwd=WORKSPACE,
        text=True,
        capture_output=True,
        timeout=300,
    )
    combined = proc.stdout + '\n' + proc.stderr
    (case_dir / 'lean.log').write_text(combined)
    if proc.returncode == 0:
        raise HarnessError(f'rejection case {name} unexpectedly elaborated cleanly')
    if expected_substring not in combined:
        raise HarnessError(
            f'rejection case {name} failed with unexpected diagnostic:\n'
            f'expected: {expected_substring}\nactual:\n{combined}'
        )
    if 'Fixture.sol:' not in combined:
        raise HarnessError(f'rejection case {name} missing source location:\n{combined}')
    return {'case': name, 'expected': expected_substring, 'passed': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', help='run only the named rejection case')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='batch-permit-approval-rejections-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [c for c in CASES if not args.only or c[0] == args.only]
    if args.only and not selected:
        raise HarnessError(f'unknown rejection case {args.only}')
    results = []
    for name, source, root_decl, expected in selected:
        res = run_case(output, name, source, root_decl, expected)
        results.append(res)
        print(f'pass rejection {name}', flush=True)
    write_json(output / 'summary.json', {'passed': True, 'cases': results})
    print(f'all {len(results)} batch permit approval rejection controls passed: {output}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
