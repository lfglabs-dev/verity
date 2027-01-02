"""`verity-import-check` auto mode agrees with `solidity_import` (#3265 B01, B09, B56, B57).

Without `--function` the CLI imports each discovered contract whole, as `solidity_import` without
`function` clauses does, and discovers contracts with the requested compiler settings. Each case
runs the built CLI on a fixture of its own and asserts its `--json` result exactly:

- `fallback-root`: a contract whose entry points are a getter and a payable `fallback()`: both are
  roots and both import (the CLI used to drop the fallback, and skipped a contract with only one).
- `receive-root`: `receive()` is a root and whole-contract import rejects it, located, as
  `solidity_import` does (the CLI used to report the contract `[supported]`). Its constructor
  writes storage, and a rejected import must not claim that the deployment is modelled: both
  deployment fields are `null`.
- `deployment`: constructor writes are listed as deployment code the model does not run, in
  `--json` and on the text status line.
- `discovery-settings`: a solc 0.8.24 source using `tstore` compiles only for `--evm-version
  cancun`; discovery must use it (it used to compile with solc's default, `shanghai`, and skip the
  file).
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / '.lake/build/bin/verity-import-check'
HEADER = '// SPDX-License-Identifier: MIT\npragma solidity {};\n'

FALLBACK = '''contract FallbackRoot {
    uint256 public hits;

    fallback() external payable {}
}
'''

RECEIVE = '''contract ReceiveRoot {
    uint256 public version;

    constructor() {
        version = 1;
    }

    function setVersion(uint256 v) external {
        version = v;
    }

    receive() external payable {}
}
'''

DEPLOYMENT = '''contract DeploymentWrites {
    address public owner;
    uint256 public cap;

    constructor(uint256 initialCap) {
        owner = msg.sender;
        cap = initialCap;
    }
}
'''

TRANSIENT = '''contract TransientStore {
    uint256 public x;

    function f(uint256 v) external {
        x = v;
    }

    function g(uint256 v) external {
        assembly {
            tstore(0, v)
        }
    }
}
'''


def run(project, entry, *flags):
    argv = [str(CLI), str(project), '--entry', entry, '--verity-root', str(ROOT), '--json', *flags]
    result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=1800)
    try:
        payload = json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise SystemExit(f'{entry}: no JSON output\n{result.stdout}\n{result.stderr}') from error
    return result.returncode, payload, argv


def text_run(argv):
    argv = [a for a in argv if a != '--json']
    return subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=1800).stdout


def only(payload, entry):
    results = payload.get('results', [])
    if len(results) != 1:
        raise SystemExit(f'{entry}: expected one contract, got {payload}')
    return results[0]


def expect(name, condition, detail):
    if not condition:
        raise SystemExit(f'FAIL {name}: {detail}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--no-build', action='store_true')
    args = parser.parse_args()
    if not args.no_build:
        subprocess.run(['lake', 'build', 'verity-importer-check'], cwd=ROOT, check=True,
                       timeout=7200)
    solc0824 = ROOT / '.lake/solidity-import/solc-0.8.24'
    if not solc0824.exists():
        subprocess.run([sys.executable, str(ROOT / 'scripts/setup_solc_import.py'), '--version',
                        '0.8.24', '--output', str(solc0824)], cwd=ROOT, check=True, timeout=600)
    base = args.output.resolve() if args.output else Path(tempfile.mkdtemp(
        prefix='import-check-cli-', dir=ROOT / '.lake'))
    base.mkdir(parents=True, exist_ok=True)

    def project(name, version, body):
        directory = base / name
        directory.mkdir(parents=True, exist_ok=True)
        (directory / f'{name}.sol').write_text(HEADER.format(version) + '\n' + body)
        return directory, f'{name}.sol'

    for pipeline in ('--via-ir', '--legacy'):
        label = pipeline.lstrip('-')
        directory, entry = project('FallbackRoot', '0.8.34', FALLBACK)
        code, payload, _ = run(directory, entry, pipeline)
        result = only(payload, entry)
        expect(f'fallback-root-{label}', code == 0 and result['status'] == 'supported'
               and result['roots'] == ['hits()', 'fallback()'] and result['supportedRoots'] == 2,
               result)
        print(f'pass fallback-root-{label}', flush=True)

        directory, entry = project('ReceiveRoot', '0.8.34', RECEIVE)
        code, payload, _ = run(directory, entry, pipeline)
        result = only(payload, entry)
        message = '\n'.join(result['messages'])
        expect(f'receive-root-{label}', code == 1 and result['status'] == 'error'
               and result['roots'] == ['version()', 'setVersion(uint256)', 'receive()']
               and result['supportedRoots'] == 0
               and 'ReceiveRoot.sol:15:5: FunctionDefinition: [solidity-import:unsupported] '
                   'whole-contract import of ReceiveRoot does not support receive entrypoints'
               in message
               and result['deploymentModelled'] is None
               and result['unmodelledDeployment'] is None, result)
        print(f'pass receive-root-{label}', flush=True)

        directory, entry = project('DeploymentWrites', '0.8.34', DEPLOYMENT)
        code, payload, argv = run(directory, entry, pipeline)
        result = only(payload, entry)
        sites = ['  DeploymentWrites.sol:9:9 ExpressionStatement: constructor statement is not '
                 'modelled (in DeploymentWrites)',
                 '  DeploymentWrites.sol:10:9 ExpressionStatement: constructor statement is not '
                 'modelled (in DeploymentWrites)']
        expect(f'deployment-{label}', code == 0 and result['status'] == 'supported'
               and result['deploymentModelled'] is False
               and result['unmodelledDeployment'] == sites, result)
        text = text_run(argv)
        expect(f'deployment-text-{label}', '[deployment not modelled: 2 site(s)]' in text
               and sites[0] in text and sites[1] in text, text)
        print(f'pass deployment-{label}', flush=True)

        directory, entry = project('TransientStore', '0.8.24', TRANSIENT)
        code, payload, _ = run(directory, entry, pipeline, '--solc', '0.8.24+commit.e11b9ed9',
                               '--evm-version', 'cancun')
        result = only(payload, entry)
        expect(f'discovery-settings-{label}', code == 0 and result['status'] == 'supported'
               and result['roots'] == ['x()', 'f(uint256)', 'g(uint256)']
               and result['deploymentModelled'] is True, result)
        print(f'pass discovery-settings-{label}', flush=True)
    print('import-check CLI parity passed')
    return 0


if __name__ == '__main__':
    sys.exit(main())
