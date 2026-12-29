#!/usr/bin/env python3
"""Focused real-source checks: ratified stage is not proposed macro semantics."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'docs/design'
PREFIX = 'G2-ROADMAP-4-REWRITE-'
ANCHOR = 'docs/design/roadmap/ROADMAP-v1-plus.md#4-v13-rewrite-macro'
# Static reviewed ownership, deliberately not generated from the ledger/manifest.
OWNERS = {
    'EXPANSION-ORDER': 'Expansion happens **before** type checking',
    'EXPANSION-AST': 'the result is an ordinary AST',
    'TYPE-CHECK': 'then checked like hand-written code',
    'SAFE-CHECK': 'macro output has no Safe shortcut',
    'HYGIENE': 'names created inside a macro cannot collide',
    'NO-IO': 'do I/O',
    'NO-EXTERNAL': 'call outside code during expansion',
    'DEPTH-LIMIT': 'depth and node count',
    'NODE-LIMIT': 'depth and node count',
    'CALLSITE-DIAGNOSTIC': 'call site',
    'EXPANSION-DIAGNOSTIC': 'name the expansion',
    'USER-ANNOTATION-ENGINE': 'built on the same engine',
    'EXPAND-TOOL': '`claw expand` shows the expansion result',
    'SIZE-LINT': 'a lint for macros generating more than N nodes',
    'SOURCE-SPAN': 'Every macro-generated node carries its origin location',
    'AST-ONLY-ENGINE': 'The expander only manipulates the AST; no arbitrary logic',
}


class TestRewriteSourceOwnership(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = (BASE / 'FEATURE-STATUS.md').read_text(encoding='utf-8')
        cls.rows = {}
        for line in cls.ledger.splitlines():
            if line.startswith('| G2-'):
                cells = [cell.strip() for cell in line.strip('|').split('|')]
                if cells[0] in cls.rows:
                    raise AssertionError('duplicate canonical atom: ' + cells[0])
                cls.rows[cells[0]] = cells
        cls.manifest = json.loads((BASE / 'feature-status-atoms.json').read_text(encoding='utf-8'))
        cls.index = {item['id']: item for item in json.loads((BASE / 'feature-status-source-index.json').read_text(encoding='utf-8'))['atoms']}

    def test_each_proposed_rule_has_one_canonical_owner_and_verbatim_source(self):
        expected = {PREFIX + suffix for suffix in OWNERS}
        self.assertEqual({key for key in self.rows if key.startswith(PREFIX)}, expected)
        roadmap = (BASE / 'roadmap/ROADMAP-v1-plus.md').read_text(encoding='utf-8')
        section = roadmap.split('## 4. v1.3 `rewrite` (macro)', 1)[1].split('\n## 5.', 1)[0]
        for suffix, phrase in OWNERS.items():
            ident = PREFIX + suffix
            with self.subTest(atom=ident):
                self.assertEqual(self.rows[ident][1], 'ROADMAP:4')
                self.assertEqual(self.rows[ident][3], '[diusulkan]')
                self.assertEqual(self.manifest[ident], {'source_anchor': ANCHOR, 'fixtures': [], 'assertions': []})
                entry = self.index[ident]
                self.assertEqual(entry['source'], 'ROADMAP:4')
                self.assertEqual(entry['source_anchor'], ANCHOR)
                self.assertIn(entry['source_excerpt'], section)
                self.assertIn(phrase, entry['source_excerpt'])
                self.assertIn(entry['requirement_description'], self.rows[ident][4])

    def test_ratified_stage_is_separate_from_semantics_and_generic_gate(self):
        ident = 'G2-PRD-15-REWRITE'
        row = self.rows[ident]
        self.assertEqual(row[1], 'PRD:15')
        self.assertEqual(row[3], '[diputuskan]')
        self.assertIn('Only rewrite staging/existence', row[4])
        self.assertIn('✅ Decided: enters **v1.x**, not v1.', self.index[ident]['source_excerpt'])
        self.assertEqual(self.manifest[ident]['source_anchor'], 'docs/design/prd/PRD.md#15-foreign-c-annotations-and-rewrite')
        self.assertIn('ROADMAP header', row[6])
        self.assertIn('S80 is only historical migration provenance', row[7])
        self.assertEqual(self.rows['G2-PLAN-M10'][1], 'PLAN:M10')
        self.assertIn('G2 remains NOT CLOSED', self.ledger)
        self.assertNotIn('Discrepancy for separate reconciliation', self.ledger)

    def test_roadmap_header_and_historical_migration_are_not_rewritten(self):
        roadmap = (BASE / 'roadmap/ROADMAP-v1-plus.md').read_text(encoding='utf-8')
        self.assertIn('Nothing is decided except: `rewrite` (macro) exists in v1.x', roadmap)
        plan = (BASE / 'prd/PRD-CHANGES-v0.1-to-v1.0.md').read_text(encoding='utf-8')
        self.assertIn('Label `[diusulkan]`, moved to the v1+ roadmap document', plan)
        self.assertIn('no `cat` example in this section', plan)


if __name__ == '__main__':
    unittest.main()
