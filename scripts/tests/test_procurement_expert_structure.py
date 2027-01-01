"""Paragraphs in the Ministry's 2016 procurement expert measures (财库〔2016〕198号)."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from parsers import child_paths, extract_refs_for_corpus, parse_single_markdown


LAW = "government_procurement_expert_measures"
FILE = Path("corpus") / f"{LAW}.md"


def read(law=LAW, data=None):
    return {a.article_no: a for a in parse_single_markdown(
        law, ROOT / FILE, FILE.as_posix(), source_bytes=data
    )}


class ProcurementExpertStructureTests(unittest.TestCase):
    def test_paragraphs_preserve_text_items_and_source_lines(self):
        # Independent printing in the Ministry gazette:
        # https://www.mof.gov.cn/gkml/caizhengwengao/wg2016/wg201612/201704/t20170424_2586519.htm
        articles = read()
        raw = (ROOT / FILE).read_bytes()
        self.assertEqual(articles, read(data=raw))
        physical = read("other_document", raw)
        counts = {4: 3, 6: 2, 12: 2, 13: 2, 16: 4, 18: 5, 20: 2, 21: 3, 27: 4}
        self.assertEqual(list(articles), list(range(1, 37)))
        lines = raw.decode("utf-8").splitlines()
        for n, art in articles.items():
            with self.subTest(article=n):
                self.assertEqual([p.para_no for p in art.paragraphs],
                                 list(range(1, counts.get(n, 1) + 1)))
                self.assertEqual(art.full_text.replace("\n", ""), physical[n].full_text.replace("\n", ""))
                self.assertEqual(child_paths(art), child_paths(physical[n]))
                self.assertEqual(art.line_no, physical[n].line_no)
                for p in art.paragraphs:
                    self.assertIn(p.text, lines[p.line_no - 1])
        self.assertEqual(child_paths(articles[6]), [[1, i] for i in range(1, 7)])
        self.assertTrue(articles[6].paragraphs[0].items[-1].endswith("不良行为记录。"))
        self.assertTrue(articles[6].paragraphs[1].text.startswith("对评审专家数量较少的专业"))
        self.assertEqual(child_paths(articles[16]), [[1, 1], [1, 2], [1, 3]])
        self.assertIn("。采购人或者采购代理机构发现", articles[16].paragraphs[1].text)
        self.assertIn("。评审活动完成后", articles[20].paragraphs[0].text)

    def test_each_printed_break(self):
        # Use the final words before each break, independently of paragraph openings.
        ends = {
            4: ("国家评审专家库。", "资源共享。"),
            6: ("不良行为记录。",),
            12: ("评审专家。",),
            13: ("评审专家。",),
            16: ("公正进行的关系。", "应当要求其回避。", "评审活动。"),
            18: ("独立评审。", "说明情况。", "商业秘密。", "财政部门报告。"),
            20: ("做出标注。",),
            21: ("履行情况。", "作出说明。"),
            27: ("评审活动。", "评审活动。", "评审活动。"),
        }
        articles = read()
        for n, endings in ends.items():
            paragraphs = articles[n].paragraphs
            self.assertEqual(len(paragraphs), len(endings) + 1)
            for p, suffix in zip(paragraphs, endings):
                with self.subTest(article=n, paragraph=p.para_no):
                    self.assertTrue((p.items[-1] if p.items else p.text).endswith(suffix))

    def test_reference_sites_and_targets(self):
        refs = extract_refs_for_corpus({LAW: read()})
        self.assertEqual([(r.source_para, r.target_article, r.target_para, r.resolved)
                          for r in refs if r.source_article == 6 and r.words == "前款"],
                         [(2, 6, 1, True)])
        self.assertEqual([(r.source_para, r.resolved) for r in refs
                          if r.source_article == 16 and r.target_article == 13], [(3, True)])

    def test_do_not_resolve_a_real_first_paragraph_error(self):
        raw = "第六条 申请材料见前款。另有规定的，依照其规定。".encode("utf-8")
        articles = read(data=raw)
        self.assertEqual(len(articles[6].paragraphs), 1)
        refs = extract_refs_for_corpus({LAW: articles})
        self.assertEqual([(r.source_para, r.resolved) for r in refs if r.words == "前款"], [(1, False)])

    def test_existing_paragraph_break_and_unrelated_items(self):
        raw = (ROOT / FILE).read_text(encoding="utf-8")
        separate = raw.replace("。对评审专家数量较少", "。\n\n对评审专家数量较少")
        self.assertNotEqual(raw, separate)
        self.assertEqual(read(data=separate.encode())[6].full_text, read()[6].full_text)
        other = read("other_document")
        self.assertEqual(len(other[6].paragraphs), 1)
        self.assertIn("前款", other[6].paragraphs[0].items[-1])
        # A quoted phrase under a different item cannot start a new paragraph.
        example = "第六条 条件如下：\n（一）引例。对评审专家数量较少的专业，作专题研究。"
        self.assertEqual(len(read(data=example.encode())[6].paragraphs), 1)
