"""Owned local Foundry node for genuine, separately committed EVM transactions."""
from __future__ import annotations

import http.client
import json
import os
from pathlib import Path
import re
import shutil
import socket
import struct
import subprocess
import time
from urllib.request import Request, urlopen

from .engine import HarnessError
from .stateful import validate_observation

# Limits sized for a runner shared by several checks at once. A node that exits
# is detected at once (its connections are refused or reset, and `poll()` reports
# its exit); only a node that is alive but does not answer waits for these.
STARTUP_SECONDS = 120
RPC_SECONDS = 300
GENESIS_TIMESTAMP = 1000000000
# Printed by the node itself once its HTTP listener is bound; `--port 0` lets the
# kernel choose the port at that bind, so no other process can hold it. The line
# ending is required: a line still being written could show a truncated port.
LISTENING = re.compile(r'^Listening on 127\.0\.0\.1:(\d+)\r?\n', re.MULTILINE)


def listener_owned_by(pid, port):
    """Whether process `pid` holds the IPv4 listening socket on 127.0.0.1:`port`.

    Read from /proc. Returns None where /proc/net/tcp does not exist (non-Linux
    hosts), where the port alone, reported by the node in its own log, is the proof.
    """
    try:
        rows = Path('/proc/net/tcp').read_text().splitlines()[1:]
    except OSError:
        return None
    local = '%08X:%04X' % (struct.unpack('=I', socket.inet_aton('127.0.0.1'))[0], port)
    # Fields: sl, local_address, rem_address, st (0A = LISTEN), ..., inode (10th).
    inodes = {f'socket:[{fields[9]}]' for fields in map(str.split, rows)
              if len(fields) > 9 and fields[1] == local and fields[3] == '0A'}
    if not inodes:
        return False
    try:
        descriptors = os.listdir(f'/proc/{pid}/fd')
    except OSError:
        return False
    for descriptor in descriptors:
        try:
            if os.readlink(f'/proc/{pid}/fd/{descriptor}') in inodes:
                return True
        except OSError:
            continue
    return False


class Anvil:
    def __init__(self, directory, hardfork='osaka', code_size_limit=None, gas_limit=None):
        self.directory = Path(directory)
        self.hardfork = hardfork
        # EIP-170's limit by default; a contract compiled for a fork that raises it needs more.
        self.code_size_limit = code_size_limit
        # anvil's block gas limit by default; deploying a large contract may need more.
        self.gas_limit = gas_limit
        self.process = None
        self.log = None
        self.counter = 0

    def __enter__(self):
        self.directory.mkdir(parents=True, exist_ok=True)
        log_path = self.directory / 'anvil.log'
        self.log = log_path.open('w')
        # Not `--quiet`: the node must print the port it bound. Its per-request
        # log is switched off below, once the node has proved it is ours.
        argv = ['anvil', '--host', '127.0.0.1', '--port', '0', '--hardfork', self.hardfork,
                '--timestamp', str(GENESIS_TIMESTAMP), '--chain-id', '31337', '--steps-tracing',
                # Old block states go here, not to `~/.foundry/anvil/tmp`, where a stopped
                # node leaves them for ever.
                '--cache-path', str((self.directory / 'anvil-states').resolve())]
        if self.code_size_limit is not None:
            argv += ['--code-size-limit', str(int(self.code_size_limit))]
        if self.gas_limit is not None:
            argv += ['--gas-limit', str(int(self.gas_limit))]
        try:
            self.process = subprocess.Popen(argv, stdout=self.log, stderr=subprocess.STDOUT)
            deadline = time.monotonic() + STARTUP_SECONDS
            port = None
            while port is None:
                match = LISTENING.search(log_path.read_text(errors='replace'))
                if match:
                    port = int(match.group(1))
                elif self.process.poll() is not None:
                    raise HarnessError(f'owned Anvil node exited with code {self.process.returncode} '
                                       f'before listening: {self._log_tail()}')
                elif time.monotonic() > deadline:
                    raise HarnessError(f'owned Anvil node did not listen within {STARTUP_SECONDS} s; '
                                       f'see {log_path}')
                else:
                    time.sleep(0.05)
            # Prove the listener is our process before the first request, and
            # that it is still alive after the answer.
            if listener_owned_by(self.process.pid, port) is False:
                raise HarnessError(f'the listener on port {port} is not the owned Anvil process '
                                   f'{self.process.pid} ({self._state()}); an `anvil` wrapper script '
                                   f'that does not exec the node also causes this; see {log_path}')
            self.url = f'http://127.0.0.1:{port}'
            if self.rpc('eth_chainId') != '0x7a69':
                raise HarnessError('unexpected local chain identity')
            if self.process.poll() is not None:
                raise HarnessError(f'owned Anvil node exited with code {self.process.returncode} '
                                   f'while answering its first request: {self._log_tail()}')
            self.rpc('anvil_setLoggingEnabled', False)
            # A block mined without an explicit timestamp (deployments, setup,
            # `anvil_mine` fillers) takes its parent's timestamp, not the host
            # clock, so a stalled runner cannot move it past a later transaction's
            # explicit timestamp. Blocks before the first explicit one therefore
            # carry the genesis timestamp.
            self.rpc('anvil_setBlockTimestampInterval', 0)
            self.provenance = {
                'version': subprocess.check_output(['anvil', '--version'], text=True,
                                                   timeout=STARTUP_SECONDS).strip(),
                'arguments': argv, 'hardfork': self.hardfork, 'chainId': 31337,
                'genesisTimestamp': GENESIS_TIMESTAMP, 'blockTimestampInterval': 0,
            }
            (self.directory / 'node.json').write_text(json.dumps(self.provenance, indent=2) + '\n')
            return self
        except BaseException:
            self.__exit__(None, None, None)
            raise

    def _log_tail(self):
        try:
            return (self.directory / 'anvil.log').read_text(errors='replace').strip()[-2000:] or '(empty log)'
        except OSError:
            return '(no log)'

    def _state(self):
        code = self.process.poll() if self.process is not None else None
        return 'still running' if code is None else f'exited with code {code}'

    def __exit__(self, *unused):
        if self.process is not None and self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait(timeout=5)
        shutil.rmtree(self.directory / 'anvil-states', ignore_errors=True)
        if self.log is not None:
            self.log.close()

    def rpc(self, method, *params):
        """One JSON-RPC request on a fresh connection; never resent.

        A failure (no answer within `RPC_SECONDS`, a refused or reset connection,
        a malformed answer) is a harness error naming the method and the node's state.
        """
        self.counter += 1
        request = {'jsonrpc': '2.0', 'id': self.counter, 'method': method, 'params': list(params)}
        try:
            with urlopen(Request(self.url, json.dumps(request).encode(),
                                 {'Content-Type': 'application/json'}), timeout=RPC_SECONDS) as response:
                result = json.load(response)
        except (OSError, http.client.HTTPException, ValueError) as error:
            log = self.directory / 'anvil.log'
            # `urlopen` reports a connect timeout as a URLError whose reason is the timeout.
            if isinstance(error, TimeoutError) or isinstance(getattr(error, 'reason', None), TimeoutError):
                raise HarnessError(f'RPC {method}: no answer from the owned Anvil node within '
                                   f'{RPC_SECONDS} s ({self._state()}); see {log}') from error
            raise HarnessError(f'RPC {method} to the owned Anvil node failed ({self._state()}): '
                               f'{error}; see {log}') from error
        if not isinstance(result, dict) or result.get('id') != self.counter or 'error' in result or 'result' not in result:
            raise HarnessError(f'RPC {method} failed: {result}')
        return result['result']

    def transact(self, transaction):
        """Mine one real transaction; retain receipts and traces for inspection."""
        txhash = self.rpc('eth_sendTransaction', transaction)
        deadline = time.monotonic() + RPC_SECONDS
        receipt = None
        while receipt is None and time.monotonic() < deadline:
            receipt = self.rpc('eth_getTransactionReceipt', txhash)
            if receipt is None:
                time.sleep(0.05)
        if not isinstance(receipt, dict) or receipt.get('transactionHash') != txhash:
            raise HarnessError('missing mined transaction receipt')
        call = self.rpc('debug_traceTransaction', txhash, {'tracer': 'callTracer'})
        prestate = self.rpc('debug_traceTransaction', txhash, {'tracer': 'prestateTracer'})
        record = {'transaction': transaction, 'receipt': receipt, 'call': call, 'prestate': prestate}
        if isinstance(call, dict) and call.get('error') == 'invalid opcode: INVALID':
            record['exceptionalTrace'] = self.rpc('debug_traceTransaction', txhash,
                {'disableMemory': True, 'disableStack': True, 'disableStorage': True})
        (self.directory / f'{txhash}.json').write_text(json.dumps(record, indent=2) + '\n')
        return record

    def observe(self, record, ident, slots=(), allow_invalid=False):
        """Read exact post-state at the mined block, including rolled-back slots."""
        receipt, call, prestate = (record[k] for k in ('receipt', 'call', 'prestate'))
        status = receipt.get('status')
        if status not in ('0x0', '0x1') or not isinstance(call, dict) or not isinstance(prestate, dict):
            raise HarnessError('invalid execution trace')
        outcome = 'ok' if status == '0x1' else 'revert'
        if status == '0x0' and call.get('error') != 'execution reverted':
            if not allow_invalid:
                raise HarnessError('exceptional halt or resource failure is not a Solidity revert')
            trace = record.get('exceptionalTrace', {})
            steps = trace.get('structLogs', [])
            tx_gas = record.get('transaction', {}).get('gas')
            if (call.get('error') != 'invalid opcode: INVALID' or trace.get('failed') is not True or
                    not steps or steps[-1].get('op') != 'INVALID' or steps[-1].get('depth') != 1 or
                    tx_gas is None or int(receipt['gasUsed'], 16) != int(tx_gas, 16)):
                raise HarnessError('exceptional halt or resource failure is not a Solidity revert')
            outcome = 'invalid'
        if status == '0x1' and 'error' in call:
            raise HarnessError('receipt and trace status disagree')
        touched = set()
        for account, state in prestate.items():
            if not isinstance(state, dict) or not isinstance(state.get('storage', {}), dict):
                raise HarnessError('invalid prestate storage trace')
            touched.update((account, slot) for slot in state.get('storage', {}))
        observed = touched | set(map(tuple, slots))
        storage = [[account, slot, self.rpc('eth_getStorageAt', account, slot, receipt['blockNumber'])]
                   for account, slot in sorted(observed)]
        events = []
        for log in receipt['logs']:
            if log.get('removed') is not False:
                raise HarnessError('unconfirmed or removed transaction log')
            events.append({'address': log['address'], 'topics': log['topics'], 'data': log['data']})
        row = {'id': ident, 'status': outcome,
               'data': call.get('output', '0x'), 'touched': [list(k) for k in sorted(touched)],
               'storage': storage, 'events': events}
        validate_observation(row)
        return row


class SequenceAdapter:
    """Replay a pinned deployment and transaction sequence on a fresh owned node.

    Addresses are concrete and identical across routes (same deployer/nonces).
    Callers supply route-specific calldata and explicit block timestamps; this
    initial storage is installed verbatim from the fixture. ABI values and
    emitted events are observed without normalization.
    """
    def __init__(self, directory, bytecodes, initial_storage=(), calldata_key='data', observer=None,
                 code_size_limit=None, deploy_gas=10000000, expected_code=(), initial_balances=(),
                 allow_invalid=False):
        self.directory = Path(directory)
        self.code_size_limit = code_size_limit
        self.deploy_gas = int(deploy_gas)
        self.bytecodes = tuple(bytecodes)
        self.initial_storage = tuple(tuple(row) for row in initial_storage)
        # Optional (account, runtime) pairs every replay's deployments must reproduce exactly.
        self.expected_code = tuple(tuple(row) for row in expected_code)
        # Optional (account, balance_wei) pairs funded after deployment via `anvil_setBalance`.
        self.initial_balances = tuple((account, int(balance)) for account, balance in initial_balances)
        self.calldata_key = calldata_key
        self.observer = observer
        self.allow_invalid = bool(allow_invalid)
        self.runs = 0

    def __call__(self, transactions, plan):
        if len(transactions) != len(plan):
            raise HarnessError('slot plan does not cover the transaction sequence')
        directory = self.directory / str(self.runs)
        self.runs += 1
        observations, receipts = [], []
        gas_limit = max(self.deploy_gas, 30000000) if self.deploy_gas > 10000000 else None
        with Anvil(directory, code_size_limit=self.code_size_limit, gas_limit=gas_limit) as node:
            deployer = node.rpc('eth_accounts')[0]
            for code in self.bytecodes:
                deployment = node.transact({'from': deployer, 'data': code, 'gas': hex(self.deploy_gas)})
                if deployment['receipt']['status'] != '0x1':
                    raise HarnessError('fixture deployment failed')
            for account, code in self.expected_code:
                if node.rpc('eth_getCode', account, 'latest') != code:
                    raise HarnessError(f'deployed runtime of {account} differs from the probe deployment')
            for account, slot, value in self.initial_storage:
                node.rpc('anvil_setStorageAt', account, slot, value)
            for account, balance in self.initial_balances:
                node.rpc('anvil_setBalance', account, hex(balance))
            for transaction, slots in zip(transactions, plan):
                # Require exact environments. Silently filling these from the
                # host clock would make block-dependent imports incomparable.
                required = ('id', 'sender', 'target', self.calldata_key, 'value', 'timestamp', 'blockNumber')
                if any(key not in transaction for key in required):
                    raise HarnessError('incomplete transaction environment')
                timestamp, number = transaction['timestamp'], transaction['blockNumber']
                if type(timestamp) is not int or type(number) is not int or timestamp < 0:
                    raise HarnessError('invalid transaction block environment')
                next_number = int(node.rpc('eth_blockNumber'), 16) + 1
                if number < next_number:
                    raise HarnessError('requested block number precedes transaction position')
                # A reduced sequence preserves each surviving transaction's
                # block environment. Fill deleted positions with empty blocks.
                if number > next_number:
                    node.rpc('anvil_mine', hex(number - next_number), '0x0')
                node.rpc('evm_setNextBlockTimestamp', timestamp)
                request = {'from': transaction['sender'], 'to': transaction['target'],
                           'data': transaction[self.calldata_key], 'value': transaction['value'],
                           'gas': hex(10000000)}
                result = node.transact(request)
                block = node.rpc('eth_getBlockByHash', result['receipt']['blockHash'], False)
                if int(block['timestamp'], 16) != timestamp or int(block['number'], 16) != number:
                    raise HarnessError('mined transaction environment changed')
                observations.append(
                    node.observe(result, transaction['id'], slots, allow_invalid=self.allow_invalid)
                    if self.observer is None
                    else self.observer(node, result, transaction['id'], slots))
                receipts.append({'id': transaction['id'], 'transactionHash': result['receipt']['transactionHash']})
        (directory / 'sequence.json').write_text(json.dumps(
            {'bytecodes': self.bytecodes, 'initialStorage': self.initial_storage,
             'calldataKey': self.calldata_key, 'node': node.provenance,
             'transactions': transactions, 'receipts': receipts,
             'slots': plan, 'observations': observations}, indent=2) + '\n')
        return observations
