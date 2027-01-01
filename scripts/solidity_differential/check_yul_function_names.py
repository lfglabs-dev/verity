"""A/B/C differential check for Yul functions named like a builtin of a later EVM (#3333).

`clz` is a function of the contract before Osaka, `mcopy`, `tload`, `tstore` and `blobhash` before
Cancun, `basefee` before London. Each contract is imported and compiled for the EVM version in its
name.
"""
import argparse
from pathlib import Path
import sys
import tempfile

from .check_yul_constant_binding import run

VERSIONS = ('prague', 'shanghai', 'berlin')
WORDS = [0, 1, 2, 7, 255, 2**128, 2**255 + 2, 2**256 - 1]

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--evm-version', choices=VERSIONS)
    parser.add_argument('--output', type=Path)
    args, rest = parser.parse_known_args()
    if args.evm_version is None:
        args.output = args.output or Path(tempfile.mkdtemp(prefix='yul-function-names-',
                                                           dir='.lake'))
    for version in VERSIONS if args.evm_version is None else (args.evm_version,):
        contract = f'YulFunctionNames{version.capitalize()}'
        output = args.output / version if args.evm_version is None else args.output
        run(__doc__, f'yul-function-names-{version}', contract, (f'{contract}.sol',), WORDS, [],
            rest + (['--output', str(output)] if output else []))
    sys.exit(0)
