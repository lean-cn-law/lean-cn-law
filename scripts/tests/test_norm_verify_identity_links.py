"""Reviewed identity links retain separately pinned bodies and exact editions."""
import copy
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from generation import build_norm_verify as gen


class IdentityLinksTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / 'corpus').mkdir()
        text = self.root / 'corpus/fixture.md'
        text.write_text('independently pinned corpus body')
        self.corpora = [dict(id='fixture', local_file='corpus/fixture.md', title_zh='Fixture Act',
                             amended_date='2020-01-01', effective_date='2020-02-01',
                             sha256=hashlib.sha256(text.read_bytes()).hexdigest())]
        self.index = [dict(law_id='native', title_zh='Fixture Act', effective_date='2020-02-01',
                           sha256='native-body-digest')]
        self.sources = {'snapshot': dict(law='native', edition='2020-01-01',
                                        effective='2020-02-01', sha256='native-body-digest')}
        self.links = [dict(corpus_id='fixture', national_law_id='native', source='https://official.example/fixture')]

    def run_links(self, **overrides):
        return gen.attach_reviewed_law_aliases(self.sources, corpora=self.corpora,
                    index=self.index, links=self.links, root=self.root, **overrides)

    def test_explicit_link_preserves_distinct_bodies_and_native_identity(self):
        result = self.run_links()['snapshot']
        self.assertEqual(result['law'], 'native')
        self.assertEqual(result['sha256'], 'native-body-digest')
        self.assertNotEqual(result['sha256'], self.corpora[0]['sha256'])
        self.assertTrue(gen.source_matches(result, 'fixture', '2020-01-01'))
        self.assertFalse(gen.source_matches(result, 'fixture', '2021-01-01'))
        self.assertFalse(gen.source_matches(result, 'unrelated', '2020-01-01'))

    def test_reviewed_alias_participates_in_deterministic_text_regressions(self):
        sources = self.run_links()
        quote = "甲决定事项；乙负责监督。"
        def inventory(terms, edition="2020-01-01", law="fixture"):
            binding = dict(directModel=True, registration="registered", law=law,
                           edition=edition, article=1, suffix=0, paragraph="1",
                           quotation=quote, module="Fixture.Model", declaration="Fixture.Model.rule",
                           mappedText=[dict(terms=terms)])
            return [row for row in gen.text_mapping_inventory([binding])
                    if gen.unique_text_mapping_source(row, sources) is not None]
        complete = inventory(["甲决定事项", "乙负责监督"])
        partial = inventory(["甲决定事项"])
        self.assertEqual(len(complete), 1)
        # Keep the alias and independently anchored raw coordinates intact.
        self.assertEqual(complete[0]["key"][:2], ["fixture", "2020-01-01"])
        self.assertEqual(gen.unique_text_mapping_source(complete[0], sources), sources["snapshot"])
        affected = {"Fixture.Model"}
        self.assertEqual(gen.newly_unmapped_clauses(complete, complete, affected), [])
        self.assertEqual(gen.newly_unmapped_clauses(complete, partial, affected)[0]["text"], "乙负责监督")
        self.assertTrue(gen.missing_text_mapping_spans(complete, partial, affected))
        self.assertEqual(inventory([quote], edition="2021-01-01"), [])
        self.assertEqual(inventory([quote], law="unreviewed"), [])
        sources["duplicate"] = copy.deepcopy(sources["snapshot"])
        self.assertEqual(inventory([quote]), [])

    def test_equal_title_does_not_create_link(self):
        self.links = []
        self.sources['snapshot']['law_aliases'] = ['untrusted-input']
        self.assertEqual(self.run_links()['snapshot']['law_aliases'], [])

    def test_wrong_dates_or_digest_cannot_link(self):
        for field in ['edition', 'effective', 'sha256']:
            original = self.sources['snapshot'][field]
            self.sources['snapshot'][field] = 'wrong'
            self.assertEqual(self.run_links()['snapshot']['law_aliases'], [])
            self.sources['snapshot'][field] = original
        self.index[0]['effective_date'] = '2020-01-01'
        self.assertEqual(self.run_links()['snapshot']['law_aliases'], [])

    def test_changed_corpus_digest_is_rejected(self):
        (self.root / 'corpus/fixture.md').write_text('changed body')
        with self.assertRaisesRegex(ValueError, 'digest'):
            self.run_links()

    def test_ambiguous_snapshot_is_not_chosen(self):
        self.sources['other'] = copy.deepcopy(self.sources['snapshot'])
        self.assertTrue(all(not r['law_aliases'] for r in self.run_links().values()))

    def test_alias_cannot_impersonate_another_registered_law(self):
        self.index.append(dict(law_id='fixture', title_zh='Different law',
                               effective_date='2020-02-01', sha256='other-body'))
        with self.assertRaisesRegex(ValueError, 'collides'):
            self.run_links()

    def test_incomplete_link_is_rejected(self):
        del self.links[0]['source']
        with self.assertRaisesRegex(ValueError, 'Incomplete'):
            self.run_links()

class HistoricalExtentTest(unittest.TestCase):
    def test_complete_excerpt_and_overlap_are_distinct(self):
        claim = dict(paragraph='1', quotation='aa')
        self.assertEqual(gen.historical_quote_extent(claim, 'Article 1 ', 'Article 1 aa'), 'exactParagraph')
        self.assertEqual(gen.historical_quote_extent(claim, 'Article 1 ', 'Article 1 aa b'), 'uniqueExcerpt')
        for text in ['Article 1 aaa', 'Article 1 a', 'Article 1 bb']:
            with self.assertRaisesRegex(ValueError, 'missing or ambiguous'):
                gen.historical_quote_extent(claim, 'Article 1 ', text)
        with self.assertRaises(ValueError):
            gen.historical_quote_extent(dict(claim, paragraph='2'), 'Article 1 ', 'Article 1 aa')

if __name__ == '__main__':
    unittest.main()
