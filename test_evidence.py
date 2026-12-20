"""Falsification tests for the finite calculations and dependency reports."""
from copy import deepcopy
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
import re
import subprocess
import sys
import unittest

import verify
import verify_independent
from audit_evidence import check_reports

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / 'witness_wave4_spectral.json').read_text('utf8'))


class EvidenceTests(unittest.TestCase):
    def test_threshold(self):
        def total(n):
            return sum(gcd(i, d) == 1 for d in range(1, n+1) for i in range(1, d+1))
        for r, expected in [(16, 242), (50, 2324)]:
            self.assertEqual(5 + 3 * (total(r) - 1), expected)
        self.assertEqual(Fraction(242, 32), Fraction(121, 16))

    def test_lean_inputs(self):
        src = (ROOT / 'lean/Wave4Spectral/MainBounds.lean').read_text('utf8')
        lines = [l for l in src.splitlines() if re.match(r'^\s*checkTier[45] \(mkQ ', l)]
        self.assertEqual(len(lines), 12)
        for k, line in zip((9, *range(22, 33)), lines):
            row = DATA['world_records_12'][str(k)]
            self.assertTrue(line.strip().startswith('checkTier' + str(row['n']) + ' '))
            actual = [Fraction(int(a), int(b)) for a, b in re.findall(r'mkQ (\d+) (\d+)', line)]
            self.assertEqual(actual, [Fraction(*v) for v in (
                *row['rhos'], row['gamma'], row['C_k_UB'])], k)

    def test_row_provenance(self):
        for check in (verify.verify_records, verify_independent.verify_blind_records):
            self.assertEqual(check(DATA), 12)
            for key, value in [('k', 9), ('gamma', [1,100]), ('prior_C_k', [21,1])]:
                altered = deepcopy(DATA)
                altered['world_records_12']['32'][key] = value
                with self.assertRaises(AssertionError):
                    check(altered)
            altered = deepcopy(DATA)
            altered['world_records_12']['32'] = altered['world_records_12']['9']
            with self.assertRaises(AssertionError):
                check(altered)

    def test_optimized_mode_refused(self):
        for name in ('verify.py', 'verify_independent.py'):
            p = subprocess.run([sys.executable, '-O', str(ROOT / name)], capture_output=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(b'Assertions are required', p.stderr)

    def test_duplicate_keys(self):
        for parser in (verify.unique_fields, verify_independent.unique_fields):
            with self.assertRaises(ValueError):
                json.loads('{"n":4,"n":5}', object_pairs_hook=parser)

    def test_reports(self):
        names = ['M.a', 'M.b']
        a = "'M.a' does not depend on any axioms"
        b = "'M.b' depends on axioms: [propext,\n Quot.sound]"
        good = a + '\n' + b
        check_reports(good, names)
        for bad in ('', a, b + '\n' + a, good + '\n' + a, good.replace('Quot.sound', 'sorryAx'),
                    good.replace('propext', 'NewAxiom'), good + '\nunexpected'):
            with self.assertRaises(ValueError):
                check_reports(bad, names)


if __name__ == '__main__':
    unittest.main()
