"""Execute near-miss inputs against the actual scalar Denote JSON adapter."""
import copy
from pathlib import Path
import tempfile

from .denote import SequenceAdapter
from .engine import HarnessError, write_json


def main():
    output = Path(tempfile.mkdtemp(prefix='denote-rejections-', dir='.lake')).resolve()
    account = '0x' + '11' * 20
    foreign = '0x' + '22' * 20
    slot = '0x' + '00' * 32
    adapter = SequenceAdapter(output / 'runs',
        Path('Contracts/SolidityImportSmoke/SequenceModel.lean'), account)
    valid = {'id': '0', 'function': 'change', 'args': [7], 'sender': foreign,
        'target': account, 'value': '0x0', 'timestamp': 1000000100, 'blockNumber': 2,
        'data': '0x75322e47' + format(7, '064x')}
    rows = adapter([valid], [[]])
    if rows[0]['status'] != 'ok' or rows[0]['storage'][0][2] != '0x' + format(7, '064x'):
        raise HarnessError('positive Denote rejection-test control failed')
    # A value sent to a function that is not payable is the dispatcher's empty revert (the
    # `callvalue` check runs before the body), not an adapter error, and nothing of it is kept; a
    # call that selects no function of a model without `receive` and `fallback` reverts the same
    # way, whatever it carries.
    nothing = {'id': '0', 'status': 'revert', 'data': '0x', 'touched': [], 'storage': [],
               'events': []}
    for name, changes in (
            ('value-to-nonpayable', {'value': '0x1'}),
            ('empty-default-call', {'default': True, 'data': '0x', 'args': []}),
            ('empty-default-call-with-value', {'default': True, 'data': '0x', 'args': [],
                                               'value': '0x5'}),
            ('unmatched-default-call', {'default': True, 'data': '0xdeadbeef', 'args': []}),
            ('unmatched-default-call-with-arguments',
             {'default': True, 'data': '0xdeadbeef' + format(7, '064x'), 'args': [7]})):
        rows = adapter([{**valid, **changes}], [[]])
        if rows != [nothing]:
            raise HarnessError(f'{name}: the dispatcher revert differs: {rows}')
    cases = [
        ('foreign-target', {'target': foreign}, [], 'foreign model target'),
        ('foreign-observation', {}, [[foreign, slot]], 'foreign storage observation'),
        ('unknown-function', {'function': 'missing'}, [], 'must resolve uniquely'),
        ('argument-payload-mismatch', {'args': []}, [], 'differs from model argument words'),
        ('wrong-selector', {'data': '0x57de26a4' + format(7, '064x')}, [],
         'selector differs from model function'),
        ('unknown-selector', {'data': '0x00000000' + format(7, '064x')}, [],
         'selector does not resolve to a model function'),
        ('word-overflow', {'args': [1 << 256]}, [], 'uint256 integer'),
        ('duplicate-identity', {}, [], 'unique model transaction ids'),
        # Calldata that selects a function is not a default call, and empty calldata selects none.
        ('default-dispatch-of-a-selected-function', {'default': True}, [],
         'default dispatch declared for calldata that selects a model function'),
        ('empty-calldata-without-default', {'data': '0x', 'args': []}, [],
         'word-aligned source calldata'),
        ('empty-default-call-with-arguments', {'default': True, 'data': '0x', 'args': [7]}, [],
         'differs from model argument words'),
    ]
    receipts = []
    for name, changes, slots, diagnostic in cases:
        tx = {**copy.deepcopy(valid), **changes}
        transactions = [tx, copy.deepcopy(tx)] if name == 'duplicate-identity' else [tx]
        try:
            adapter(transactions, [slots for _ in transactions])
        except HarnessError as exc:
            if diagnostic not in str(exc):
                raise HarnessError(f'{name}: unexpected failure: {exc}') from exc
            receipts.append({'case': name, 'diagnostic': str(exc)})
        else:
            raise HarnessError(f'{name}: unsupported input was accepted')
    # A genuinely truncated ABI payload is a contract revert, not an adapter error.
    # Keep it distinct from inconsistent JSON metadata in the mismatch test above.
    truncated = {**valid, 'args': [], 'data': '0x75322e47'}
    rows = adapter([truncated], [[]])
    expected = {'id': '0', 'status': 'revert', 'data': '0x',
                'touched': [], 'storage': [], 'events': []}
    if rows != [expected]:
        raise HarnessError(f'truncated calldata observation differs: {rows}')
    write_json(output / 'truncated-calldata.json', {'transaction': truncated, 'rows': rows})
    write_json(output / 'rejections.json', receipts)
    print(f'Positive Denote controls and {len(cases)} precise rejections passed: {output}')


if __name__ == '__main__':
    main()
