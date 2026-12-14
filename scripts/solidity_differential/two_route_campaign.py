"""Shared A/B/C campaign skeleton for imported fixtures, on the four solc pipelines.

One fixture contract is compiled by solc (A), imported through the `solidity_import` model
driver and run on Denote (B), and compiled by the Verity compiler (C). Helper contracts (real
callees: responders, oracles, policies) are deployed after the fixture at nonces 1, 2, ...,
the same on every route. Every transaction is replayed one by one on owned anvil nodes (A, C)
and in the Lean sequence runner (B), comparing status, return / revert data, logs and every
touched storage slot. A divergence is shrunk to a deletion-minimal sequence.

Pipelines: solc 0.8.35 (the default) and 0.8.34, each via-IR (`--solc`) or legacy
(`--legacy`), with the same `optimizerRuns := 466`, `osaka`, `bytecodeHash := none` profile
on the solc and importer sides. The model driver template carries one `PROFILE` literal and
one source anchor; both are rewritten per pipeline.

Routes. A campaign runs A/B/C on a word-aligned plan, because Denote takes calldata as the
selector plus whole words (with `Setup.environment`, the byte-call program that answers for the
helper contracts; a fixture without callees needs none); a campaign with `raw` also runs A/C on
a plan with arbitrary calldata (any length). A campaign whose helpers Denote cannot run gives
`no_b_reason`, written into the report and the summary: it runs A/C only, on one plan. Nothing
is ever A/C-only silently.

`--negative-control` replaces the compiled route with solc's bytecode for the fixture with one
source mutation applied (`Campaign.mutant`), which must diverge from solc's original.
"""
import argparse
import hashlib
from pathlib import Path
import shutil
import sys
import tempfile
from typing import Callable, NamedTuple, Optional

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_msg_data_return import replay_two_routes
from .check_selector_responder import address, roots
from .denote import SequenceAdapter as Denote
from .engine import RELEASES, ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
# The default compiler first: solc 0.8.35 is the one the importer's first users build with.
SOLC_VERSIONS = ('0.8.35', '0.8.34')
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
# The helper mocks pin `pragma solidity 0.8.34` and are not under test: they are compiled once, by
# this solc with the via-IR profile, whatever pipeline the fixture is built with.
HELPER_SOLC = '0.8.34'
# Route B answers a byte call from the program of `Setup.environment` and stops, with this text,
# on a request outside the program's domain (`executeChecked`): an out-of-domain request never
# becomes a Solidity revert, so no verdict is claimed for it.
OUTSIDE_ORACLE_DOMAIN = 'byte call request outside adversary domain'


class Helper(NamedTuple):
    """A contract deployed beside the fixture: `contract` of `source` (a key of the campaign's
    `helper_sources`) with these constructor arguments. It is deployed at the next nonce of the
    fixture's deployer, so its account is `address(1 + position)`. Helper sources are compiled
    separately from the fixture (`compile_helpers`), so a mock pinned to one solc version runs on
    every pipeline."""
    source: str
    contract: str
    types: tuple = ()
    values: tuple = ()


class Setup(NamedTuple):
    """The state installed before the first transaction, as every route sees it.

    `storage` rows `(account, slot word, value word)` and `balances` `(account, wei)` are
    installed on the EVM routes with `anvil_setStorageAt` / `anvil_setBalance`; `storage` is
    also given to Denote. `environment` is the Denote byte-call environment (route B) that
    answers for the helpers, `None` for a fixture without callees; `self_balance` is the
    fixture's balance there.
    """
    storage: tuple = ()
    balances: tuple = ()
    environment: Optional[dict] = None
    self_balance: Optional[int] = None


class Campaign(NamedTuple):
    """One feature's campaign.

    `plan(count, seed, target, accounts, aligned)` lists its transactions (`aligned`: selector
    plus whole words only, as Denote can run them); `setup(accounts)` returns its `Setup`;
    `check(rows, calls)` gets route A's observations and the transactions and raises
    `HarnessError` for a run that did not exercise what it claims to. `no_b_reason` makes the
    campaign A/C only and says why Denote cannot run it; `lean_command` replaces the Denote
    adapter's Lean invocation (for a larger interpreter stack); `signatures` maps a root the
    driver lists by the source name of a struct parameter (`f(Batch, uint256)`) to its ABI
    signature (`f((uint256,bytes),uint256)`), the key of solc's method identifiers. `functions`
    is for a hand-written driver (no `solidity_import`, so no source anchor or profile to
    rewrite): the ABI signatures of the external functions of its model, in model order.
    """
    name: str
    scope: str
    fixture: Path
    driver: Path
    contract: str
    plan: Callable
    minimum: int
    seed: int
    helpers: tuple = ()
    helper_sources: dict = {}
    setup: Callable = lambda accounts: Setup()
    mutant: Optional[tuple] = None
    no_b_reason: Optional[str] = None
    raw: bool = False
    check: Optional[Callable] = None
    lean_command: Optional[tuple] = None
    signatures: dict = {}
    functions: Optional[tuple] = None


def selector(signature):
    return keccak(text=signature)[:4]


class Plan:
    """The transactions of one sequence against `target`, built call by call.

    `add` ABI-encodes `signature`'s arguments (`extra` raw bytes may follow); `raw` takes the
    calldata as is. A call whose calldata is the selector plus whole words also carries its
    argument words for Denote; with `aligned` every call must be such a call.
    """

    def __init__(self, target, helpers, aligned):
        self.target, self.aligned, self.calls = target, aligned, []
        # Block 1 is the fixture's deployment, then one block per helper: the first
        # transaction is mined in the block after them.
        self.first_block = helpers + 2

    def add(self, signature, types=(), values=(), *, extra=b'', value=0, sender=SENDER):
        return self.raw(signature[:signature.index('(')],
                        selector(signature) + encode(list(types), list(values)) + extra,
                        value=value, sender=sender)

    def raw(self, name, data, *, value=0, sender=SENDER, default=False):
        """A call with this calldata. `default` marks a call that selects no function of the
        model (empty calldata, or a selector it does not have): it reaches `receive`, `fallback`
        or a bare revert, and Denote may run it with empty calldata too."""
        index = len(self.calls)
        call = {'id': str(index), 'function': name, 'sender': sender, 'target': self.target,
                'data': '0x' + data.hex(), 'value': hex(value),
                'timestamp': 1000000100 + index, 'blockNumber': self.first_block + index}
        if len(data) >= 4 and (len(data) - 4) % 32 == 0:
            call['args'] = [int.from_bytes(data[i:i + 32], 'big') for i in range(4, len(data), 32)]
        elif default and not data:
            call['args'] = []
        elif self.aligned:
            raise HarnessError('a word-aligned plan holds a call with unaligned calldata')
        if default:
            call['default'] = True
        self.calls.append(call)
        return call


def driver_functions(template, signatures):
    """The roots a model driver imports, as ABI signatures: a root listed with the source name of
    a struct parameter is renamed by `signatures`, every other root is taken as listed. `receive()`
    is the receive entrypoint, not a function: solc's method identifiers do not list it and the
    compiler takes no selector for it, so it is left out."""
    return [signatures.get(root, root) for root in roots(template) if root != 'receive()']


def render_driver(template, anchor, directory, solc_version, legacy):
    """The model driver of `directory/Sequence.sol` on one pipeline: its source anchor and
    import profile rewritten, so the importer asks the same solc, via-IR or legacy, as route A."""
    if template.count(anchor) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{RELEASES[solc_version]["long_version"]}", '
               f'evmVersion := "osaka", viaIR := {"false" if legacy else "true"}, '
               'optimizerRuns := some 466, bytecodeHash := "none" }')
    return (template.replace(anchor, f'from "{directory}" entry "Sequence.sol"')
            .replace(PROFILE, profile))


def solc_settings(legacy):
    return {'evmVersion': 'osaka', 'viaIR': not legacy,
            'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}


def apply_mutant(source, mutant):
    """`source` with the negative control's one mutation applied at its one site."""
    if source.count(mutant[0]) != 1:
        raise HarnessError('nonunique negative-control mutation site')
    return source.replace(*mutant)


def compile_helpers(directory, campaign):
    """The helper sources' contracts, compiled by `HELPER_SOLC` with the via-IR profile on every
    pipeline (the fixture's pipeline is the one under test, not the mocks')."""
    if not campaign.helper_sources:
        return {}
    return solc_compile({
        'language': 'Solidity',
        'sources': {name: {'content': (ROOT / path).read_text()}
                    for name, path in campaign.helper_sources.items()},
        'settings': {**solc_settings(False), 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object']}}},
    }, directory, directory / 'helpers-solc',
        solc=ROOT / f'.lake/solidity-import/solc-{HELPER_SOLC}')['contracts']


def build(directory, campaign, solc_version, legacy, model=True):
    """Compile every route's code. Returns a dict with the rendered `driver`, the creation code
    of the fixture on route A (`sourceCode`) and C (`compiledCode`; `None` without `model`, which
    the negative control does not need), the negative control's replacement for C (`mutantCode`,
    or `None`), the helpers' creation code and runtime code, and the roots."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / campaign.fixture).read_text()
    template = (ROOT / campaign.driver).read_text()
    anchor = f'from "Contracts/SolidityImportSmoke" entry "{Path(campaign.fixture).name}"'
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    # A hand-written driver names no source and no profile: it is run as it is.
    driver.write_text(template if campaign.functions is not None
                      else render_driver(template, anchor, directory, solc_version, legacy))
    selection = ['evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']
    contracts = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {**solc_settings(legacy), 'outputSelection': {'*': {'*': selection}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    helper_contracts = compile_helpers(directory, campaign)
    fixture = contracts['Sequence.sol'][campaign.contract]
    identifiers = fixture['evm']['methodIdentifiers']
    functions = (list(campaign.functions) if campaign.functions is not None
                 else driver_functions(template, campaign.signatures))
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    compiled = None
    if model:
        write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
        command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
                 directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
        generated = solc_compile({
            'language': 'Yul',
            'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
            'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                         'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
        if len(generated) != 1:
            raise HarnessError('expected exactly one compiled model object')
        compiled = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    mutant = None
    if campaign.mutant is not None:
        mutant = '0x' + solc_compile({
            'language': 'Solidity',
            'sources': {'Sequence.sol': {'content': apply_mutant(source, campaign.mutant)}},
            'settings': {**solc_settings(legacy), 'outputSelection': {'*': {'*': [
                'evm.bytecode.object']}}},
        }, directory, directory / 'mutant-solc', solc=solc)['contracts']['Sequence.sol'][
            campaign.contract]['evm']['bytecode']['object']
    helpers, runtimes = [], []
    for helper in campaign.helpers:
        artifact = helper_contracts[helper.source][helper.contract]['evm']
        helpers.append('0x' + artifact['bytecode']['object']
                       + encode(list(helper.types), list(helper.values)).hex())
        runtimes.append('0x' + artifact['deployedBytecode']['object'])
    return {'driver': driver, 'functions': functions, 'source': source,
            'sourceCode': '0x' + fixture['evm']['bytecode']['object'],
            'compiledCode': compiled, 'mutantCode': mutant, 'helpers': helpers, 'runtimes': runtimes}


def answerable(replay):
    """The shrinker's replay of one candidate sequence. A candidate (a deletion of the original
    sequence) on which route B leaves the oracle domain has no verdict: it does not reproduce the
    divergence and is not a reduction, instead of ending the run. Every other failure still
    propagates, and the divergence itself is always found on the whole sequence, whose replay is
    not wrapped: a sequence that leaves the domain there is a harness error, never a detection."""

    def reproduce(transactions):
        try:
            return replay(transactions)
        except HarnessError as error:
            if OUTSIDE_ORACLE_DOMAIN not in str(error):
                raise
            return []

    return reproduce


def replay_pair(directory, tag, calls, codes, helpers, setup, shrink_attempts):
    """A/C replay of `calls`: `codes` is the (route A, route C) creation code of the fixture."""
    adapters = {route: EVM(directory / f'{tag}-{label}', [code, *helpers], setup.storage,
                           initial_balances=setup.balances)
                for route, label, code in (('source', 'A', codes[0]), ('compiled', 'C', codes[1]))}
    result = replay_two_routes(calls, adapters)
    reduced = None
    if result['divergences']:
        reduced = shrink_sequence(
            calls, lambda txs: replay_two_routes(txs, adapters)['divergences'],
            max_attempts=max(2, shrink_attempts))
    return result, reduced


def replay_triple(directory, tag, calls, built, caller, accounts, setup, shrink_attempts,
                  lean_command=None):
    """A/B/C replay of the word-aligned `calls`."""
    helpers = built['helpers']
    lean = {} if lean_command is None else {'lean_command': tuple(lean_command)}
    adapters = {
        'source': EVM(directory / f'{tag}-A', [built['sourceCode'], *helpers], setup.storage,
                      initial_balances=setup.balances),
        'model': Denote(directory / f'{tag}-B', built['driver'], caller, setup.storage,
                        byte_call_environment=setup.environment,
                        account_code=list(zip(accounts, built['runtimes'])),
                        self_balance=setup.self_balance, **lean),
        'compiled': EVM(directory / f'{tag}-C', [built['compiledCode'], *helpers], setup.storage,
                        initial_balances=setup.balances)}
    result = replay_three_routes(calls, adapters)
    reduced = None
    if result['divergences']:
        reduced = shrink_sequence(
            calls, answerable(lambda txs: replay_three_routes(txs, adapters)['divergences']),
            max_attempts=max(2, shrink_attempts))
    return result, reduced


def campaign_passes(campaign, setup, transactions, seed, caller, accounts):
    """`(tag, routes, calls)` of every pass of one run."""

    def calls(aligned, seed):
        built = campaign.plan(transactions, seed, caller, accounts, aligned)
        if not built:
            raise HarnessError('empty transaction plan')
        return built

    if campaign.no_b_reason:
        return [('raw', 'AC', calls(False, seed))]
    if campaign.helpers and setup.environment is None:
        raise HarnessError('helper contracts need a Denote environment, or `no_b_reason`')
    passes = [('aligned', 'ABC', calls(True, seed))]
    if campaign.raw:
        passes.append(('raw', 'AC', calls(False, seed + 1)))
    return passes


def run(directory, campaign, transactions, seed, shrink_attempts, solc_version, legacy,
        negative_control=False):
    """Run one pipeline; returns (passed, report). A negative control passes when it diverges."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    built = build(directory, campaign, solc_version, legacy, model=not negative_control)
    caller = address(0)
    accounts = [address(i + 1) for i in range(len(campaign.helpers))]
    setup = campaign.setup(accounts)
    passes = campaign_passes(campaign, setup, transactions, seed, caller, accounts)
    report = {'campaign': campaign.name, 'solc': solc_version, 'legacy': legacy,
              'negativeControl': negative_control, 'seed': seed, 'functions': built['functions'],
              'noBReason': campaign.no_b_reason,
              'sourceSha256': hashlib.sha256(built['source'].encode()).hexdigest(),
              'driverSha256': hashlib.sha256(built['driver'].read_bytes()).hexdigest(),
              'passes': {}}
    failed = False
    if negative_control:
        if built['mutantCode'] is None:
            raise HarnessError('this campaign has no negative control')
        tag, _, calls = passes[0]
        write_json(directory / f'{tag}-transactions.json', calls)
        # The control only has to diverge: its reduction is discarded, so it is not worth the
        # replays (two attempts is the minimum `replay_pair` makes).
        result, _ = replay_pair(directory, f'{tag}-negative', calls,
                                (built['sourceCode'], built['mutantCode']), built['helpers'],
                                setup, 0)
        report['passes'][tag] = {'routes': 'AC', 'transactions': calls,
                                 'observations': result['observations'],
                                 'divergences': result['divergences']}
        summarize(report)
        write_json(directory / 'campaign.json', report)
        return bool(result['divergences']), report
    for tag, routes, calls in passes:
        write_json(directory / f'{tag}-transactions.json', calls)
        if routes == 'ABC':
            result, reduced = replay_triple(directory, tag, calls, built, caller, accounts, setup,
                                            shrink_attempts, campaign.lean_command)
        else:
            result, reduced = replay_pair(directory, tag, calls,
                                          (built['sourceCode'], built['compiledCode']),
                                          built['helpers'], setup, shrink_attempts)
        report['passes'][tag] = {'routes': routes, 'transactions': calls,
                                 'observations': result['observations'],
                                 'divergences': result['divergences']}
        if reduced is not None:
            write_json(directory / f'{tag}-reduced.json', reduced)
            # `reduced.json`, the witness the mutation driver reads, is the first divergent pass.
            if not failed:
                write_json(directory / 'reduced.json', reduced)
            failed = True
        elif campaign.check is not None:
            campaign.check(result['observations']['source'], calls)
    summarize(report)
    write_json(directory / 'campaign.json', report)
    return not failed, report


def summarize(report):
    """Top-level `transactions` and `divergences` of every pass, for the mutation drivers."""
    report['transactions'] = [tx for p in report['passes'].values() for tx in p['transactions']]
    report['divergences'] = [d for p in report['passes'].values() for d in p['divergences']]


def require_statuses(rows, statuses=('ok', 'revert')):
    """A campaign that never reaches a success and a revert proves nothing about either."""
    if {row['status'] for row in rows} != set(statuses):
        raise HarnessError(f'campaign must exercise exactly these statuses: {sorted(statuses)}')


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def main(campaign, description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('--transactions', type=int, default=campaign.minimum)
    parser.add_argument('--seed', type=int, default=campaign.seed)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--solc', choices=SOLC_VERSIONS, default=SOLC_VERSIONS[0])
    parser.add_argument('--legacy', action='store_true', help='legacy (non-via-IR) pipeline')
    parser.add_argument('--negative-control', action='store_true',
                        help='replace the compiled route with the mutated source; must diverge')
    args = parser.parse_args()
    if args.transactions < campaign.minimum:
        parser.error(f'at least {campaign.minimum} transactions cover every shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix=f'{campaign.name}-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    passed, report = run(output, campaign, args.transactions, args.seed, args.shrink_attempts,
                         args.solc, args.legacy, args.negative_control)
    label = f'{campaign.name} (solc {args.solc}, {"legacy" if args.legacy else "via-IR"})'
    if not passed:
        raise SystemExit(f'{label}: '
                         + ('the negative control did not diverge' if args.negative_control
                            else 'routes diverge') + f': {output}')
    routes = '/'.join(sorted({p['routes'] for p in report['passes'].values()}))
    write_json(output / 'summary.json', {
        'passed': True, 'campaign': campaign.name, 'solc': args.solc, 'legacy': args.legacy,
        'negativeControl': args.negative_control, 'transactions': args.transactions,
        'seed': args.seed, 'routes': routes, 'noBReason': report['noBReason'],
        'scope': campaign.scope})
    print(f'{label}: ' + ('negative control diverges' if args.negative_control
                          else f'routes agree ({routes})') + f': {output}')
    return 0


def main_variants(name, campaigns, description):
    """`main` for a feature whose fixture comes in several variants, one `Campaign` per name in
    `campaigns` (each with its own contract and driver, the same transactions budget, seed and
    scope). Every variant runs in `<output>/<variant>`, a failing one does not stop the others, and
    the run fails if any variant does (for the negative control: if any variant does not
    diverge). `<output>/campaign.json` merges the variants' reports in the shape the mutation
    drivers read (`transactions`, `divergences`, `passes` keyed `<variant>/<pass>`), and
    `<output>/reduced.json` is the first divergent variant's witness."""
    first = next(iter(campaigns.values()))
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('--transactions', type=int, default=first.minimum)
    parser.add_argument('--seed', type=int, default=first.seed)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--solc', choices=SOLC_VERSIONS, default=SOLC_VERSIONS[0])
    parser.add_argument('--legacy', action='store_true', help='legacy (non-via-IR) pipeline')
    parser.add_argument('--negative-control', action='store_true',
                        help='replace the compiled route with the mutated source; must diverge')
    args = parser.parse_args()
    if args.transactions < first.minimum:
        parser.error(f'at least {first.minimum} transactions cover every shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix=f'{name}-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    label = f'{name} (solc {args.solc}, {"legacy" if args.legacy else "via-IR"})'
    reports, failed = {}, []
    for variant, campaign in campaigns.items():
        passed, reports[variant] = run(output / variant, campaign, args.transactions, args.seed,
                                       args.shrink_attempts, args.solc, args.legacy,
                                       args.negative_control)
        if not passed:
            failed.append(variant)
    merged = {'campaign': name, 'solc': args.solc, 'legacy': args.legacy,
              'negativeControl': args.negative_control, 'seed': args.seed,
              'variants': list(campaigns), 'passes': {
                  f'{variant}/{tag}': value for variant, report in reports.items()
                  for tag, value in report['passes'].items()}}
    summarize(merged)
    write_json(output / 'campaign.json', merged)
    for variant in failed:
        if (output / variant / 'reduced.json').exists() and not args.negative_control:
            shutil.copyfile(output / variant / 'reduced.json', output / 'reduced.json')
            break
    if failed:
        raise SystemExit(f'{label}: variants {failed}: '
                         + ('the negative control did not diverge' if args.negative_control
                            else 'routes diverge') + f': {output}')
    routes = '/'.join(sorted({p['routes'] for r in reports.values() for p in r['passes'].values()}))
    write_json(output / 'summary.json', {
        'passed': True, 'campaign': name, 'solc': args.solc, 'legacy': args.legacy,
        'negativeControl': args.negative_control, 'transactions': args.transactions,
        'seed': args.seed, 'routes': routes, 'variants': list(campaigns),
        'noBReason': first.no_b_reason, 'scope': first.scope})
    print(f'{label}, variants {"/".join(campaigns)}: '
          + ('negative control diverges' if args.negative_control
             else f'routes agree ({routes})') + f': {output}')
    return 0


__all__ = ['Campaign', 'Helper', 'Plan', 'Setup', 'EMPTY', 'SENDER', 'SOLC_VERSIONS', 'address',
           'digest', 'main', 'main_variants', 'render_driver', 'require_statuses', 'run',
           'selector']

if __name__ == '__main__':
    sys.exit('two_route_campaign is a library: run a feature campaign module instead')
