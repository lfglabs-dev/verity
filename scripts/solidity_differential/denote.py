"""Replay adapter invoking the actual Lean Denote sequence runner."""
import hashlib
import json
from pathlib import Path
import re

from .engine import HarnessError, command, write_json
from .identity import ImplementationIdentity
from .stateful import _bytes, validate_observation
from .deployment import validate_accounts


def _uint(value):
    if type(value) is not int or not 0 <= value < 1 << 256:
        raise HarnessError('model adapter requires a uint256 integer')
    return str(value)


def _raw_calldata(tx):
    """Canonical raw payload for raw dispatch: `0x` is empty, an odd digit count is an error."""
    data = tx.get('data')
    if not isinstance(data, str) or not re.fullmatch(r'0x(?:[0-9a-f]{2})*', data):
        raise HarnessError('canonical even-length lower-case raw calldata required')
    return data


def _calldata(tx):
    """Require one identical complete payload for EVM and Denote execution: a selector and whole
    words, or, for a call that selects no function (`default`), no calldata at all (`None`)."""
    data = tx.get('data')
    if not isinstance(data, str) or not re.fullmatch(r'0x[0-9a-f]*', data):
        raise HarnessError('canonical source calldata required')
    raw = bytes.fromhex(data[2:]) if len(data) % 2 == 0 else b''
    if tx.get('default') is True and not raw and data == '0x':
        if tx.get('args') != []:
            raise HarnessError('source calldata differs from model argument words')
        return None
    if len(raw) < 4 or (len(raw) - 4) % 32:
        raise HarnessError('stateful Denote requires word-aligned source calldata')
    words = [int.from_bytes(raw[i:i+32], 'big') for i in range(4, len(raw), 32)]
    args = tx.get('args')
    if not isinstance(args, list) or any(type(arg) is not int for arg in args) or words != args:
        raise HarnessError('source calldata differs from model argument words')
    return str(int.from_bytes(raw[:4], 'big'))


def _convert_transaction(tx, slots):
    """One model transaction as the sequence runner reads it: raw by explicit opt-in, else
    word-shaped. A legacy transaction keeps carrying `data`; only `raw: true` switches the entry."""
    if not isinstance(tx, dict):
        raise HarnessError('incomplete model transaction')
    if tx.get('raw') is True:
        required = {'id', 'data', 'sender', 'target', 'value', 'timestamp', 'blockNumber'}
        if not required <= tx.keys():
            raise HarnessError('incomplete raw model transaction')
        if any(hint in tx for hint in ('function', 'args', 'selector', 'default')):
            raise HarnessError('raw transactions take their entrypoint from the payload')
        if not isinstance(tx['value'], str) or not re.fullmatch(r'0x(?:0|[1-9a-f][0-9a-f]*)', tx['value']):
            raise HarnessError('canonical transaction value quantity required')
        return {'id': tx['id'], 'raw': True, 'data': _raw_calldata(tx),
                'sender': str(int(_bytes(tx['sender'], 20), 16)),
                'target': str(int(_bytes(tx['target'], 20), 16)),
                'value': _uint(int(tx['value'], 16)),
                'timestamp': _uint(tx['timestamp']), 'blockNumber': _uint(tx['blockNumber']),
                'observe': [[str(int(_bytes(owner, 20), 16)), str(int(_bytes(slot, 32), 16))]
                            for owner, slot in slots]}
    required = {'id', 'function', 'args', 'sender', 'target', 'value', 'timestamp', 'blockNumber'}
    if not required <= tx.keys():
        raise HarnessError('incomplete model transaction')
    if not isinstance(tx['function'], str) or not isinstance(tx['args'], list):
        raise HarnessError('model function and argument array required')
    if not isinstance(tx['value'], str) or not re.fullmatch(r'0x(?:0|[1-9a-f][0-9a-f]*)', tx['value']):
        raise HarnessError('canonical transaction value quantity required')
    # Arguments first, then the payload: a word that is no `uint256` is reported as such, whatever the payload.
    args = [_uint(arg) for arg in tx['args']]
    selector = _calldata(tx)
    converted = {'id': tx['id'], 'function': tx['function'], 'args': args,
        'sender': str(int(_bytes(tx['sender'], 20), 16)),
        'target': str(int(_bytes(tx['target'], 20), 16)),
        'value': _uint(int(tx['value'], 16)),
        'timestamp': _uint(tx['timestamp']), 'blockNumber': _uint(tx['blockNumber']),
        'observe': [[str(int(_bytes(owner, 20), 16)), str(int(_bytes(slot, 32), 16))]
                    for owner, slot in slots]}
    if selector is not None:
        converted['selector'] = selector
    else:
        converted['calldataLength'] = '0'
    if tx.get('default') is True:
        # The calldata selects no function: `receive`, `fallback` or a bare revert.
        converted['defaultDispatch'] = True
    if 'observeAccounts' in tx:
        # Deployment plans are discovered from EVM traces, never by the model.
        if not isinstance(tx['observeAccounts'], list):
            raise HarnessError('planned deployment accounts require an address array')
        converted['observeAccounts'] = [str(int(_bytes(a, 20), 16)) for a in tx['observeAccounts']]
    return converted


class SequenceAdapter:
    def __init__(self, directory, driver, account, initial_storage=(), identity=None, byte_call_environment=None,
                 lean_command=('lake', 'env', 'lean', '--run'), account_nonce=None, timeout=600,
                 account_code=(), account_balance=(), foreign_nonce=(), immutables=(), self_balance=None, self_code=None,
                 block_hashes=()):
        self.directory = Path(directory).resolve()
        self.driver = Path(driver).resolve()
        if not isinstance(lean_command, (list, tuple)) or not lean_command or any(
                not isinstance(part, str) or not part for part in lean_command):
            raise HarnessError('explicit nonempty Lean invocation required')
        self.lean_command = tuple(lean_command)
        self.account = _bytes(account, 20)
        self.initial_storage = []
        self.external_storage = []
        if byte_call_environment is not None and not isinstance(byte_call_environment, dict):
            raise HarnessError('byte-call environment must be an explicit configuration object')
        self.byte_call_environment = json.loads(json.dumps(byte_call_environment))
        if account_nonce is not None and (type(account_nonce) is not int or not 0 <= account_nonce < 1 << 64):
            raise HarnessError('model account nonce must be a 64-bit integer')
        self.account_nonce = account_nonce
        if self_balance is not None and (type(self_balance) is not int or not 0 <= self_balance < 1 << 256):
            raise HarnessError('model self balance must be a uint256 integer')
        self.self_balance = self_balance
        self.timeout = timeout
        # Runtime code of the executing account, or None while it has none (its constructor
        # runs). The importer reads it through address(this) only in zero tests, so either
        # route's code serves; a runtime-only alias is outside the validated domain.
        if self_code is not None and (not isinstance(self_code, str)
                                      or not re.fullmatch(r'0x(?:[0-9a-fA-F]{2})+', self_code)):
            raise HarnessError('executing account code must be nonempty 0x-prefixed hex bytes')
        self.self_code = None if self_code is None else self_code.lower()
        # Foreign runtime code as deployed on the EVM routes (observed by code-length reads).
        self.account_code = []
        for owner, code in account_code:
            owner = _bytes(owner, 20)
            if owner == self.account or self.byte_call_environment is None:
                raise HarnessError('foreign account code requires a byte-call environment and a foreign account')
            if not isinstance(code, str) or not re.fullmatch(r'0x(?:[0-9a-fA-F]{2})*', code):
                raise HarnessError('foreign account code must be 0x-prefixed hex bytes')
            self.account_code.append([str(int(owner, 16)), code.lower()])
        # Foreign balances as held on the EVM routes (observed by code-hash reads,
        # which tell an existing account without code from an empty one).
        self.account_balance = []
        for owner, balance in account_balance:
            owner = _bytes(owner, 20)
            if owner == self.account:
                raise HarnessError('foreign account balance requires a foreign account')
            if type(balance) is not int or not 0 < balance < 1 << 256:
                raise HarnessError('foreign account balance must be a nonzero uint256')
            self.account_balance.append([str(int(owner, 16)), str(balance)])
        # Foreign nonces as held on the EVM routes (an account created with empty
        # runtime code exists through its nonce alone; observed by code-hash reads).
        self.foreign_nonce = []
        for owner, nonce in foreign_nonce:
            owner = _bytes(owner, 20)
            if owner == self.account:
                raise HarnessError('foreign account nonce requires a foreign account')
            if type(nonce) is not int or not 0 < nonce < 1 << 64:
                raise HarnessError('foreign account nonce must be a nonzero 64-bit integer')
            self.foreign_nonce.append([str(int(owner, 16)), str(nonce)])
        for owner, slot, value in initial_storage:
            owner = _bytes(owner, 20)
            row = [str(int(_bytes(slot, 32), 16)), str(int(_bytes(value, 32), 16))]
            if owner != self.account:
                if self.byte_call_environment is None:
                    raise HarnessError('foreign initial storage unsupported by scalar model adapter')
                self.external_storage.append([str(int(owner, 16)), *row])
            else:
                self.initial_storage.append(row)
        # The deployment's immutable values, by model name, as the EVM routes were constructed.
        self.immutables = []
        for name, value in immutables:
            if not isinstance(name, str) or not name or type(value) is not int or not 0 <= value < 1 << 256:
                raise HarnessError('immutables must be named 256-bit words')
            self.immutables.append([name, str(value)])
        if len({name for name, _ in self.immutables}) != len(self.immutables):
            raise HarnessError('duplicate immutable value')
        # Block hashes by number, as the EVM routes' chain has them (observed by `blockhash`
        # reads); a read of a hash inside the EVM's window that is missing here fails the replay.
        self.set_block_hashes(block_hashes)
        self.digest = hashlib.sha256(self.driver.read_bytes()).hexdigest()
        self.identity = identity or ImplementationIdentity(self.driver)
        self.runs = 0

    def set_block_hashes(self, block_hashes):
        self.block_hashes = [[_uint(number), str(int(_bytes(value, 32), 16))]
                             for number, value in block_hashes]
        if len({number for number, _ in self.block_hashes}) != len(self.block_hashes):
            raise HarnessError('duplicate block hash')

    def __call__(self, transactions, plan):
        self.identity.verify()
        if len(transactions) != len(plan):
            raise HarnessError('model slot plan length differs')
        if hashlib.sha256(self.driver.read_bytes()).hexdigest() != self.digest:
            raise HarnessError('model driver changed during sequence replay')
        directory = self.directory / str(self.runs)
        directory.mkdir(parents=True, exist_ok=False)
        self.runs += 1
        converted = [_convert_transaction(tx, slots) for tx, slots in zip(transactions, plan)]
        payload = {'account': str(int(self.account, 16)),
                   'storage': self.initial_storage, 'transactions': converted}

        if self.account_nonce is not None:
            payload['accountNonce'] = str(self.account_nonce)
        if self.self_balance is not None:
            payload['selfBalance'] = str(self.self_balance)
        if self.byte_call_environment is not None:
            payload['externalStorage'] = self.external_storage
            payload['byteCallEnvironment'] = self.byte_call_environment
        if self.account_code:
            payload['accountCode'] = self.account_code
        if self.self_code is not None:
            payload['selfCode'] = self.self_code
        if self.account_balance:
            payload['accountBalance'] = self.account_balance
        if self.foreign_nonce:
            payload['foreignNonce'] = self.foreign_nonce
        if self.block_hashes:
            payload['blockHashes'] = self.block_hashes
        if self.immutables:
            payload['immutables'] = self.immutables
        write_json(directory / 'input.json', payload)
        argv = [*self.lean_command, self.driver, directory / 'input.json', directory / 'output.json']
        command(argv, log=directory / 'lean.log', timeout=self.timeout)
        self.identity.verify()
        rows = json.loads((directory / 'output.json').read_text())
        if not isinstance(rows, list) or len(rows) != len(transactions):
            raise HarnessError('model omitted transaction observations')
        for tx, row in zip(transactions, rows):
            if 'observeAccounts' in tx:
                if not isinstance(row, dict) or 'deployment' not in row:
                    raise HarnessError('model omitted planned deployment observation')
                validate_accounts(row['deployment'])
                validate_observation({k: v for k, v in row.items() if k != 'deployment'})
            else:
                validate_observation(row)
            if tx['id'] != row['id']:
                raise HarnessError('model transaction identity differs')
        write_json(directory / 'replay.json', {'driver': str(self.driver), 'driverSha256': self.digest,
            'command': list(map(str, argv)), 'transactions': transactions, 'slots': plan})
        return rows
