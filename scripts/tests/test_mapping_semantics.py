"""Offline synthetic controls for the bilingual mapping advisory."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from mapping_semantics import scan_mapping_semantics  # noqa: E402


ZH = "docs/mapping/social/demo.md"
EN = "docs/en/mapping/social/demo.md"


class MappingSemanticsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")

    def scan(self, zh, en, paths=(ZH, EN)):
        self.write(ZH, "| 条款 | 规则 | 定理 |\n|---|---|---|\n" + zh)
        self.write(EN, "| Article | Rule | Theorem |\n|---|---|---|\n" + en)
        return scan_mapping_semantics(self.root, list(paths))

    def pair(self, zh, en):
        return self.scan(f"| 第七条 | {zh} | `rule_iff` |", f"| Art. 7 | {en} | `rule_iff` |")

    def test_explicit_contrasts(self):
        for zh, en, marker in [
            ("持有人不得披露", "The holder may disclose", "modality/holder disclose: ZH prohibition, EN permission"),
            ("持有人应当报告", "The holder may report", "modality/holder report: ZH duty, EN permission"),
            ("持有人可以申请", "The holder must not apply", "modality/holder apply: ZH permission, EN prohibition"),
            ("`A`且`B`", "B or A", "connective/A,B: ZH all, EN any"),
            (r"A\|\|B", "A ∧ B", "connective/A,B: ZH any, EN all"),
            ("须同时满足两条件", "Either condition suffices", "conditions: ZH all, EN any"),
            ("本条不适用", "This article applies.", "applicability: ZH inapplicable, EN applicable"),
            ("资料缺失时仍为待核。", "For missing records, the result is negated.", "outcome: ZH undetermined, EN negated"),
            ("输出为待核", "Returns `.negated`.", "outcome: ZH undetermined, EN negated"),
            ("结果不成立", "The result is established.", "outcome: ZH negated, EN established"),
            ("十五个工作日", "16 business days", "amount/workingDay: ZH 15, EN 16"),
            ("处二万元罚款", "A fine of 2,000 yuan", "amount/yuan: ZH 20000, EN 2000"),
            ("百分之十", "11%", "amount/percent: ZH 10, EN 11"),
            ("超过10日", "at least 10 days", "bound/calendarDay: ZH >, EN >="),
            ("五年以下", "less than 5 years", "bound/year: ZH <=, EN <"),
        ]:
            with self.subTest(zh=zh, en=en):
                report = self.pair(zh, en)
                self.assertEqual(report["status"], "WARN", report)
                self.assertEqual(len(report["items"]), 1)
                self.assertIn(marker, report["items"][0])
                self.assertIn("no legal verdict", report["detail"])

    def test_modal_requires_the_same_single_claim(self):
        for zh, en in [
            ("不得报告。获准后可登记。", "Must report."),
            ("不得报告", "Register first, then the holder must report."),
            ("持有人可以报告", "The applicant must report."),
            ("申请人可以报告", "The applicant must register."),
            ("申请人可以报告", "Must report."),
            ("甲说申请人可以报告", "The applicant must report."),
            ("申请人可以报告", "The applicant says it must report."),
            ("不得拒绝报告", "Must report."),
            ("允许不报告", "Must report."),
            ("不得不报告", "May report."),
            ("不得报告", "Must not fail to report."),
            ("严禁披露", "Must refrain from disclosure"),
            ("如果获得许可则可以报告", "Must report."),
            ("可以报告但须备案", "Must report."),
            ("A 不得 `sendNotice`", "B may `sendNotice`."),
            ("A 不得 `sendNotice`", "A may `sendOrder`."),
        ]:
            with self.subTest(zh=zh, en=en):
                self.assertEqual(self.pair(zh, en)["status"], "SKIP")
        report = self.pair("A 不得 `sendNotice`", "A may `sendNotice`.")
        self.assertEqual(report["status"], "WARN")
        self.assertIn("modality/A sendNotice", report["items"][0])

    def test_numbers_reject_invalid_or_ambiguous_units_and_negated_bounds(self):
        for zh, en in [
            ("15日", "CNY 15 days"),
            ("1万元", "CNY 10,00"),
            ("1万元", "CNY 2/3"),
            ("1万元", "CNY 1e4"),
            ("10元", "CNY 1.5 million"),
            ("3−5日", "6 days"),
            ("2至3日", "5 days"),
            ("百分之三元", "5%"),
            ("-4元", "5 yuan"),
            ("1/2元", "3 yuan"),
            ("0" * 5000 + "8元", "7 yuan"),
        ]:
            with self.subTest(zh=zh, en=en):
                self.assertEqual(self.pair(zh, en)["status"], "SKIP")
        for zh, en in [
            ("1.5万元", "CNY 15,000"),
            ("不得低于百分之三点五", "not less than 3.5 percent"),
            ("不得超过十五日", "must not exceed 15 calendar days"),
            ("五个工作日以上", "no fewer than 5 business days"),
            ("不少于5个工作日", "not at most 5 working days"),
        ]:
            with self.subTest(zh=zh, en=en):
                self.assertEqual(self.pair(zh, en)["status"], "PASS")
        report = self.pair("不得超过十五日", "less than 15 calendar days")
        self.assertIn("bound/calendarDay: ZH <=, EN <", report["items"][0])

    def test_equivalent_signals(self):
        for zh, en in [
            ("不得披露", "Must not disclose"),
            ("不可以披露", "Is not permitted to disclose"),
            ("输出为否定", "Returns `FactStatus.negated`."),
            ("申请人**应当**申请", "The applicant is required to apply."),
            ("申请人[可以](https://example.org/90)申请", "The applicant is permitted to apply."),
            ("A 或者 B", "B or A"),
            ("任一条件", "Any of the conditions"),
            ("缺少凭据时待核。", "Missing evidence leaves a result unresolved."),
            ("结果待核", "The status is unknown."),
            ("不得低于百分之五", "Shall not be less than 5%"),
            ("２万元", "CNY 20,000"),
            ("超过三天", "> 3 days"),
            ("不超过七日", "no more than 7 days"),
            ("5个工作日，3个月", "3 months and 5 working days"),
        ]:
            with self.subTest(zh=zh, en=en):
                self.assertEqual(self.pair(zh, en)["status"], "PASS")

    def test_uncertain_prose_is_explicitly_uncompared(self):
        for zh, en in [
            ("可以选择不披露，但必须登记", "May elect not to disclose"),
            ("不得拒绝申请", "Must accept the application"),
            ("不得超过两个月", "The time limit may not exceed 60 days"),
            ("缺证不应保持待核", "Result is negated"),
            ("7日，按工作日核定", "8 days, counted in working days"),
            ("30个工作日", "30 days"),
            ("5日或7日", "10 days"),
            ("100万元", "CNY 1 million"),
            ("适用条件之一", "This article does not apply."),
            ("结果成立或结果未定", "Returns negated"),
            ("A 且 B", "A or C"),
            ("A 且 B 或 C", "A or B"),
            ("人民法院和当事人", "An applicant or a holder"),
            ("未作结论", "The application is pending review."),
        ]:
            with self.subTest(zh=zh, en=en):
                report = self.pair(zh, en)
                self.assertEqual(report["status"], "SKIP", report)
                self.assertIn("without shared signals", report["items"][0])

    def test_single_side_change_dedup_and_reordered_rows(self):
        zh = "| 第七条 | 可以申请 | `request` |\n| 第七条 | 不得披露 | `secret` |"
        en = "| Art. 7 | May disclose | `secret` |\n| Art. 7 | May apply | `request` |"
        report = self.scan(zh, en, [EN])
        self.assertEqual(report, self.scan(zh, en, [ZH, EN, ZH]))
        self.assertEqual(report["name"], "mapping_semantics")
        self.assertEqual(report["status"], "WARN")
        self.assertEqual(len(report["items"]), 1)
        self.assertIn(f"{ZH}:4 / {EN}:3 [secret]", report["items"][0])

    def test_clause_only_and_colon_proof(self):
        report = self.scan("| 第十条第二款 | 可以申报 | |\n| | | `other`：应当申报 |",
                           "| Article 10(2) | Must declare | |\n| | | `other`: May declare |")
        self.assertEqual(report["status"], "WARN")
        self.assertIn("[Art.10(2)]", report["items"][0])
        self.assertIn("[other]", report["items"][1])

    def test_ambiguous_or_conflicting_proofs_do_not_fall_back_to_row_order(self):
        for en in [
            "| Article 7 | Must apply | `one` |\n| Article 7 | Must apply | `one` |",
            "| Article 8 | Must apply | `one` |",
            "| Article 7 | Must apply | `other` |",
            "| | Must apply | `one` |\n| Article 7 | Must apply | |",
        ]:
            with self.subTest(en=en):
                report = self.scan("| 第七条 | 可以申请 | `one` |", en)
                self.assertEqual(report["status"], "SKIP")
                self.assertIn("without a unique match", report["items"][0])

    def test_unrelated_missing_or_non_table_shards(self):
        self.assertEqual(scan_mapping_semantics(self.root, ["docs/topics/demo.md", "docs/mapping/README.md",
                                                            "docs/mapping/../demo.md"])["items"], [])
        self.write(ZH, "可以申请")
        report = scan_mapping_semantics(self.root, [ZH])
        self.assertEqual(report["status"], "SKIP")
        self.assertIn("cannot read pair", report["items"][0])
        self.write(EN, "```\n| Article | Rule |\n|---|---|\n| Art. 2 | Must apply |\n```")
        report = scan_mapping_semantics(self.root, [EN])
        self.assertEqual(report["status"], "SKIP")
        self.assertIn("no readable mapping table", report["items"][0])


if __name__ == "__main__":
    unittest.main()
