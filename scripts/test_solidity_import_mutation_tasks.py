#!/usr/bin/env python3
"""The importer mutation suite runs every registered storage mutant."""
from collections import Counter
import unittest
from unittest.mock import patch

import solidity_import_mutations as suite
from solidity_differential import check_storage_mutations as storage

# Run by a task of another name.
TASK_NAMES = {'import-modulo-quote': 'quote-integrity'}


def mutants_without_one_task():
    """Storage mutants that no task runs, or that more than one does."""
    runs = Counter(name for name, _, _ in suite.tasks(False))
    return [name for name in storage.MUTANTS if runs[TASK_NAMES.get(name, name)] != 1]


class ImportMutationTaskTests(unittest.TestCase):
    def test_every_storage_mutant_has_one_task(self):
        self.assertEqual(mutants_without_one_task(), [])

    def test_a_dropped_or_repeated_task_is_reported(self):
        for group in ('DIFFERENTIAL_MUTANTS', 'GUARD_MUTANTS'):
            names = [name for name in getattr(suite, group) if name in storage.MUTANTS]
            for name in (names[0], names[-1]):
                without = tuple(other for other in names if other != name)
                for changed in (without, (*names, name)):
                    with self.subTest(group=group, name=name, count=changed.count(name)):
                        with patch.object(suite, group, changed):
                            self.assertEqual(mutants_without_one_task(), [name])

    def test_every_order_guard_is_a_storage_mutant(self):
        self.assertEqual(storage.ORDER_GUARDS - set(storage.MUTANTS), set())


if __name__ == '__main__':
    unittest.main()
