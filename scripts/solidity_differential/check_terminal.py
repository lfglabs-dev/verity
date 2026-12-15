"""Compare selector-dependent calls, hash bytes and nested frame exits."""
import argparse
import json
from pathlib import Path

from .engine import ROOT, HarnessError, campaign, write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--seed', type=int, default=2438)
    args = parser.parse_args()
    fixtures = ROOT / 'Contracts/SolidityImportSmoke'
    config = json.loads((fixtures / 'differential-terminal.json').read_text())
    args.output.mkdir(parents=True, exist_ok=False)
    for function in ('readFrame', 'digestWord', 'nestedPair'):
        path = args.output / f'{function}.json'
        write_json(path, {**config, 'function': function, 'project': str(fixtures),
                          'corpus': str(fixtures / config['corpus'])})
        report = campaign(path, args.output / function, 16, args.seed)
        if report['divergences'] or not report['successes']:
            raise HarnessError(f'{function}: missing successful control or divergent execution')
        if function == 'nestedPair' and not report['reverts']:
            raise HarnessError('missing nested revert control')
        print(f"{function}: {report['cases']} cases, {report['reverts']} reverts")


if __name__ == '__main__':
    main()
