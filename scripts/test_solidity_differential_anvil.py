"""Owned Anvil node: identity, deterministic setup timestamps, failure reporting.

The identity and early-exit tests use a stand-in `anvil` executable and run
everywhere; the others need Foundry's `anvil` and are skipped without it.
"""
import http.server
import os
from pathlib import Path
import shutil
import signal
import sys
import tempfile
import textwrap
import threading
import time
import unittest
from unittest.mock import patch

from solidity_differential import anvil
from solidity_differential.anvil import Anvil, SequenceAdapter
from solidity_differential.engine import HarnessError

REAL_ANVIL = shutil.which('anvil')
# Constructor: sstore(2, timestamp()); sstore(3, number()); runtime returns timestamp().
RUNTIME = '425f5260205ff3'
INITCODE = '0x' + '42600255' + '43600355' + '6007' + '6012' + '5f39' + '6007' + '5ff3' + RUNTIME
DEPLOYED = '0x5fbdb2315678afecb367f032d93f642f64180aa3'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'


def word(value):
    return '0x' + format(value, '064x')


class ForeignNode(http.server.BaseHTTPRequestHandler):
    """A JSON-RPC endpoint that claims the owned node's chain id."""
    requests = []

    def do_POST(self):
        ForeignNode.requests.append(self.rfile.read(int(self.headers['Content-Length'])))
        body = b'{"jsonrpc":"2.0","id":1,"result":"0x7a69"}'
        self.send_response(200)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *unused):
        pass


class StandInAnvilTests(unittest.TestCase):
    def setUp(self):
        self.work = Path(tempfile.mkdtemp(prefix='anvil-test-'))
        self.addCleanup(shutil.rmtree, self.work, ignore_errors=True)

    def stand_in(self, body):
        """Put an `anvil` executable running the Python `body` first on PATH."""
        bin_dir = self.work / 'bin'
        bin_dir.mkdir()
        script = bin_dir / 'anvil'
        script.write_text(f'#!{sys.executable}\n' + textwrap.dedent(body))
        script.chmod(0o755)
        return patch.dict(os.environ, {'PATH': f'{bin_dir}{os.pathsep}{os.environ["PATH"]}'})

    def test_port_is_read_only_from_a_complete_line(self):
        self.assertIsNone(anvil.LISTENING.search('banner\nListening on 127.0.0.1:45'))
        self.assertEqual(anvil.LISTENING.search('banner\nListening on 127.0.0.1:45925\n').group(1), '45925')

    @unittest.skipUnless(Path('/proc/net/tcp').exists(), 'listener ownership is read from /proc')
    def test_foreign_node_on_the_port_is_refused(self):
        server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), ForeignNode)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        ForeignNode.requests = []
        port = server.server_address[1]
        # Reports a port that another process listens on, as when the owned node
        # lost its port and a node of another check answers there.
        with self.stand_in(f'''
                import sys, time
                print('Listening on 127.0.0.1:{port}', flush=True)
                time.sleep(60)
                '''):
            with self.assertRaisesRegex(HarnessError, 'is not the owned Anvil process'):
                with Anvil(self.work / 'node'):
                    pass
        self.assertEqual(ForeignNode.requests, [])

    def test_node_that_exits_fails_fast_with_its_log(self):
        with self.stand_in('''
                import sys
                print('Error: Address already in use (os error 98)', flush=True)
                sys.exit(1)
                '''):
            start = time.monotonic()
            with self.assertRaisesRegex(HarnessError, r'exited with code 1 before listening: '
                                                      r'Error: Address already in use'):
                with Anvil(self.work / 'node'):
                    pass
        self.assertLess(time.monotonic() - start, 10)

    def test_node_that_never_listens_fails_at_the_startup_limit(self):
        with self.stand_in('''
                import time
                time.sleep(60)
                '''), patch.object(anvil, 'STARTUP_SECONDS', 1):
            with self.assertRaisesRegex(HarnessError, 'did not listen within 1 s'):
                with Anvil(self.work / 'node'):
                    pass


def stop(process):
    """Stop `process` and wait until the kernel has stopped it: on a loaded host it can still
    answer a request for a while after `kill` returns."""
    os.kill(process.pid, signal.SIGSTOP)
    os.waitpid(process.pid, os.WUNTRACED)


@unittest.skipUnless(REAL_ANVIL, 'needs Foundry anvil')
class RealAnvilTests(unittest.TestCase):
    def setUp(self):
        self.work = Path(tempfile.mkdtemp(prefix='anvil-test-'))
        self.addCleanup(shutil.rmtree, self.work, ignore_errors=True)

    def test_stalled_setup_keeps_deterministic_timestamps(self):
        """A runner stall between start and deployment moves no block timestamp."""
        enter = Anvil.__enter__

        def stalled(node):
            enter(node)
            stop(node.process)
            time.sleep(2.5)
            os.kill(node.process.pid, signal.SIGCONT)
            return node

        transactions = [{'id': str(i), 'sender': SENDER, 'target': DEPLOYED, 'data': '0x',
                         'value': '0x0', 'timestamp': timestamp, 'blockNumber': number}
                        for i, (timestamp, number) in enumerate([(1000000001, 2), (1000000009, 5)])]
        plan = [[[DEPLOYED, word(2)], [DEPLOYED, word(3)]] for _ in transactions]
        with patch.object(Anvil, '__enter__', stalled):
            rows = SequenceAdapter(self.work / 'stalled', [INITCODE])(transactions, plan)
        quick = SequenceAdapter(self.work / 'quick', [INITCODE])(transactions, plan)
        self.assertEqual(rows, quick)
        for row, (timestamp, _) in zip(rows, [(1000000001, 2), (1000000009, 5)]):
            self.assertEqual(row['data'], word(timestamp))
            # The constructor ran in block 1 at the genesis timestamp.
            self.assertEqual([value for _, _, value in row['storage']], [word(1000000000), word(1)])

    def test_setup_blocks_take_the_parent_timestamp(self):
        with Anvil(self.work / 'node') as node:
            node.transact({'from': SENDER, 'data': INITCODE, 'gas': hex(200000)})
            node.rpc('evm_setNextBlockTimestamp', 1000000050)
            node.transact({'from': SENDER, 'to': DEPLOYED, 'data': '0x', 'gas': hex(100000)})
            time.sleep(1.2)
            node.rpc('anvil_mine', '0x2', '0x0')
            node.transact({'from': SENDER, 'to': DEPLOYED, 'data': '0x', 'gas': hex(100000)})
            stamps = [int(node.rpc('eth_getBlockByNumber', hex(n), False)['timestamp'], 16)
                      for n in range(6)]
        self.assertEqual(stamps, [1000000000, 1000000000, 1000000050, 1000000050, 1000000050,
                                  1000000050])

    def test_old_block_states_leave_with_the_node(self):
        """More blocks than anvil keeps in memory: the rest goes to disk and is removed."""
        with Anvil(self.work / 'node') as node:
            states = self.work / 'node/anvil-states'
            for _ in range(600):
                node.rpc('anvil_mine', '0x1', '0x0')
            # anvil writes a state in the background after it leaves memory, and answers
            # `BlockOutOfRangeError` for its block until the file is complete.
            deadline = time.monotonic() + 60
            while True:
                try:
                    oldest = node.rpc('eth_getBalance', SENDER, '0x1')
                    break
                except HarnessError as error:
                    if 'BlockOutOfRangeError' not in str(error) or time.monotonic() > deadline:
                        raise
                    time.sleep(0.1)
            self.assertEqual(oldest, node.rpc('eth_getBalance', SENDER, 'latest'))
            self.assertTrue(any(path.is_file() for path in states.rglob('*')))
        self.assertFalse(states.exists())

    def test_dead_node_fails_fast(self):
        with Anvil(self.work / 'node') as node:
            node.process.kill()
            node.process.wait()
            start = time.monotonic()
            with self.assertRaisesRegex(HarnessError, r'RPC eth_blockNumber .*exited with code -9'):
                node.rpc('eth_blockNumber')
            self.assertLess(time.monotonic() - start, 10)

    def test_hung_node_fails_at_the_rpc_limit(self):
        with Anvil(self.work / 'node') as node, patch.object(anvil, 'RPC_SECONDS', 1):
            stop(node.process)
            try:
                with self.assertRaisesRegex(HarnessError,
                                            r'RPC eth_blockNumber: no answer .* within 1 s \(still running\)'):
                    node.rpc('eth_blockNumber')
            finally:
                os.kill(node.process.pid, signal.SIGCONT)

    def test_owned_node_proves_its_listener(self):
        with Anvil(self.work / 'node') as node:
            port = int(node.url.rsplit(':', 1)[1])
            self.assertIn(anvil.listener_owned_by(node.process.pid, port), (True, None))
            self.assertIn(anvil.listener_owned_by(os.getpid(), port), (False, None))
            self.assertEqual(node.provenance['blockTimestampInterval'], 0)


if __name__ == '__main__':
    unittest.main()
