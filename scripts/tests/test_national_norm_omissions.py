"""Unit tests for scripts/audit_national_norm_omissions.py."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import audit_national_norm_omissions as tool  # noqa: E402
from compile_national_norms import format_norm_expr  # noqa: E402
from parsers import Article, Paragraph  # noqa: E402


def _make_partial_row(
    *,
    law: str = "cn_02_015",
    edition: str = "2009-08-27",
    article: int = 8,
    suffix: int = 0,
    material: int = 40,
    mapped: int = 40,
    extracted: int = 20,
    spans: list[dict] | None = None,
    reviews: list[dict] | None = None,
    **overrides,
) -> dict:
    base = {
        "law": law,
        "edition": edition,
        "article": article,
        "suffix": suffix,
        "status": "partial",
        "material": material,
        "mapped": mapped,
        "extracted": extracted,
        "readableRecords": True,
        "unmappedSourceSpans": [],
        "ambiguousSourceSpans": [],
        "unresolvedMappingLocation": False,
        "definiteOmissions": [],
        "unverifiedSourceSpans": spans if spans is not None else [{"start": 10, "end": 18, "text": "未核验片段"}],
        "normExtractionReview": reviews or [],
        "uncheckedRecords": [],
    }
    base.update(overrides)
    return base


class TestNationalNormOmissions(unittest.TestCase):
    def test_pure_upstream_blocked_filter_excludes_model_and_projection_gaps(self) -> None:
        self.assertTrue(tool.is_pure_upstream_blocked(_make_partial_row()))
        self.assertFalse(tool.is_pure_upstream_blocked(_make_partial_row(status="complete")))
        self.assertFalse(tool.is_pure_upstream_blocked(_make_partial_row(mapped=39)))
        self.assertFalse(tool.is_pure_upstream_blocked(_make_partial_row(readableRecords=False)))
        self.assertFalse(
            tool.is_pure_upstream_blocked(
                _make_partial_row(unmappedSourceSpans=[{"start": 0, "end": 2, "text": "缺口"}])
            )
        )
        self.assertFalse(
            tool.is_pure_upstream_blocked(
                _make_partial_row(uncheckedRecords=[{"path": "1", "quote": "未投影记录"}])
            )
        )
        self.assertFalse(tool.is_pure_upstream_blocked(_make_partial_row(unresolvedMappingLocation=True)))
        self.assertFalse(
            tool.is_pure_upstream_blocked(_make_partial_row(mappedTermsPresentButUnchecked=1))
        )
        self.assertTrue(
            tool.is_pure_upstream_blocked(_make_partial_row(mappedTermsPresentButUnchecked=0))
        )

    def test_mixed_projection_gap_rows_are_excluded_and_reported(self) -> None:
        report = tool.audit_repository_omissions(ROOT, law_filter={"cn_01_001", "cn_05_018"})
        pure = {(a["law"], a["article"]) for a in report["articles"]}
        mixed = {
            (m["law"], m["article"]): m["mappedTermsPresentButUnchecked"]
            for m in report["mixed_gap_articles"]
        }
        self.assertEqual(mixed.get(("cn_01_001", "91")), 1)
        self.assertEqual(mixed.get(("cn_05_018", "7")), 1)
        self.assertNotIn(("cn_01_001", "91"), pure)
        self.assertNotIn(("cn_05_018", "7"), pure)
        self.assertIn(("cn_01_001", "64"), pure)
        self.assertEqual(report["mixed_gap_total"], len(report["mixed_gap_articles"]))
        self.assertEqual(sum(report["by_bucket"].values()), report["pure_blocked_total"])
        self.assertEqual(set(report["by_bucket"].keys()), set(tool.BUCKETS))

    def test_classify_five_buckets_and_mixed_clause(self) -> None:
        # 1. quote_only: unverified span outside quote, verbatim in structured exc/who/what/scope.
        p2_lead = "外交代表享有民事管辖豁免，但下列各项除外："
        p2_item1 = "（一）以私人身份进行的遗产继承的诉讼。"
        units_q = {
            "0": f"{p2_lead}\n{p2_item1}",
            "1": f"{p2_lead}\n{p2_item1}",
            "1.1": p2_item1,
        }
        start_item = len(p2_lead) + 1 + 3
        end_item = len(units_q["0"]) - 1
        row_q = _make_partial_row(
            law="cn_02_011",
            edition="1986-09-05",
            article=14,
            spans=[{"start": start_item, "end": end_item, "text": "以私人身份进行的遗产继承的诉讼"}],
        )
        rules_q = [
            {
                "para": 1,
                "kind": "exemption",
                "who": "外交代表",
                "what": "享有民事管辖豁免",
                "cond": [],
                "exc": ["以私人身份进行的遗产继承的诉讼"],
                "when": "",
                "amt": "",
                "scope": "",
                "quote": p2_lead,
            }
        ]
        res_q = tool.classify_article_omission(row_q, rules_q, units=units_q)
        self.assertEqual(res_q["bucket"], "quote_only")

        # 2. field_miss: unverified span IS inside Norm.quote, omitted from structured fields.
        full_q = "民族自治地方的自治机关在执行职务的时候，依照本民族自治地方自治条例的规定，使用当地通用的一种或者几种语言文字。"
        units_f = {"0": full_q, "1": full_q}
        target_f = "依照本民族自治地方自治条例的规定"
        idx_f = full_q.index(target_f)
        row_f = _make_partial_row(
            law="cn_01_001",
            edition="2018-03-11",
            article=121,
            spans=[{"start": idx_f, "end": idx_f + len(target_f), "text": target_f}],
        )
        rules_f = [
            {
                "para": 1,
                "kind": "permission",
                "who": "民族自治地方的自治机关",
                "what": "使用当地通用的一种或者几种语言文字执行职务",
                "cond": ["在执行职务的时候"],
                "exc": [],
                "when": "",
                "amt": "",
                "scope": "",
                "quote": full_q,
            }
        ]
        res_f = tool.classify_article_omission(row_f, rules_f, units=units_f)
        self.assertEqual(res_f["bucket"], "field_miss")

        # 3. total_miss: shared short word ("游行") in sentence 1 must NOT cause sentence 2 to match quote_only/partial_miss.
        s1 = "需要申请的集会、游行、示威，其负责人必须在五日前递交书面申请。"
        s2 = "申请书中应当载明集会、游行、示威的目的、方式、起止时间。"
        whole_t = s1 + s2
        units_t = {"0": whole_t, "1": whole_t}
        base_s2 = len(s1)
        spans_t = [
            {"start": base_s2 + 0, "end": base_s2 + 10, "text": "申请书中应当载明集会"},
            {"start": base_s2 + 11, "end": base_s2 + 13, "text": "游行"},
            {"start": base_s2 + 14, "end": base_s2 + 19, "text": "示威的目的"},
            {"start": base_s2 + 20, "end": base_s2 + 22, "text": "方式"},
            {"start": base_s2 + 23, "end": base_s2 + 27, "text": "起止时间"},
        ]
        row_t = _make_partial_row(spans=spans_t)
        rules_t = [
            {
                "para": 1,
                "kind": "duty",
                "who": "集会、游行、示威的负责人",
                "what": "必须在五日前递交书面申请，载明法定事项",
                "cond": [],
                "exc": [],
                "when": "五日前",
                "amt": "",
                "scope": "",
                "quote": s1,
            }
        ]
        res_t = tool.classify_article_omission(row_t, rules_t, units=units_t)
        self.assertEqual(res_t["bucket"], "total_miss")
        self.assertEqual(len(res_t["clauses"]), 1)

        # 4. partial_miss: sentence 2 in structured what (outside quote), sentence 3 missing from both.
        s3 = "逾期不通知的，视为许可。"
        whole_p = "主管机关应当在二日前书面通知负责人。不许可的，应当说明理由。" + s3
        units_p = {"0": whole_p, "1": whole_p}
        idx_s2 = whole_p.index("不许可的")
        idx_s3 = whole_p.index("逾期不通知的")
        spans_p = [
            {"start": idx_s2, "end": idx_s2 + 4, "text": "不许可的"},
            {"start": idx_s2 + 5, "end": idx_s2 + 11, "text": "应当说明理由"},
            {"start": idx_s3, "end": idx_s3 + 6, "text": "逾期不通知的"},
            {"start": idx_s3 + 7, "end": idx_s3 + 11, "text": "视为许可"},
        ]
        row_p = _make_partial_row(spans=spans_p)
        rules_p = [
            {
                "para": 1,
                "kind": "procedure",
                "who": "主管机关",
                "what": "应当在二日前书面通知负责人；不许可的，应当说明理由",
                "cond": [],
                "exc": [],
                "when": "二日前",
                "amt": "",
                "scope": "",
                "quote": "主管机关应当在二日前书面通知负责人。",
            }
        ]
        res_p = tool.classify_article_omission(row_p, rules_p, units=units_p)
        self.assertEqual(res_p["bucket"], "partial_miss")

    def test_classify_same_span_quote_and_field_matrix(self) -> None:
        sentence1 = "当事人应当在五日内提交书面材料。"
        sentence2 = "主管机关应当在三日内予以答复。"
        whole = sentence1 + sentence2
        units = {"0": whole, "1": whole}
        target = "当事人应当在五日内提交书面材料"
        start = whole.index(target)
        row = _make_partial_row(
            spans=[{"start": start, "end": start + len(target), "text": target}]
        )
        base_rule = {
            "para": 1,
            "kind": "duty",
            "who": "当事人",
            "what": target,
            "cond": [],
            "exc": [],
            "when": "",
            "amt": "",
            "scope": "",
            "quote": sentence1,
        }
        for quote, what, expected in (
            (sentence1, target, "both_hit"),
            (sentence1, "其他内容", "field_miss"),
            (sentence2, target, "quote_only"),
            (sentence2, "其他内容", "total_miss"),
        ):
            with self.subTest(quote=quote, what=what):
                rule = dict(base_rule, quote=quote, what=what)
                res = tool.classify_article_omission(row, [rule], units=units)
                self.assertEqual(res["bucket"], expected)

        other = "主管机关应当在三日内予以答复"
        other_start = whole.index(other)
        mixed_row = _make_partial_row(
            spans=[
                {"start": start, "end": start + len(target), "text": target},
                {"start": other_start, "end": other_start + len(other), "text": other},
            ]
        )
        mixed_rule = dict(base_rule, quote=whole, what=target)
        res_mixed = tool.classify_article_omission(mixed_row, [mixed_rule], units=units)
        self.assertEqual(res_mixed["bucket"], "partial_miss")

    def test_summary_only_preserves_default_validation_targets_and_exit_code(self) -> None:
        meta = {
            "law_id": "cn_99_001",
            "module": "CnLawNational.S.Demo.S001",
            "effective_date": "2020-01-01",
            "sha256": "0" * 64,
        }
        art = Article(
            law_id="cn_99_001",
            article_no=1,
            header_raw="第一条",
            paragraphs=[
                Paragraph(para_no=1, text="当事人应当在五日内提交书面材料。", line_no=1)
            ],
            open_texture=[],
            source_file="demo.md",
            line_no=1,
        )
        good_rule = {
            "kind": "duty",
            "who": "当事人",
            "what": "在五日内提交书面材料",
            "cond": [],
            "exc": [],
            "when": "五日内",
            "amt": "",
            "scope": "",
            "quote": "当事人应当在五日内提交书面材料。",
        }
        conclusion_row = _make_partial_row(
            law="cn_99_001",
            edition="2020-01-01",
            article=1,
            material=4,
            mapped=4,
            extracted=0,
            spans=[{"start": 0, "end": 4, "text": "当事人应"}],
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "reports").mkdir(parents=True)
            (root / "reports/national_300_skeleton_index.json").write_text(
                json.dumps({"statutes": [meta]}), encoding="utf-8"
            )
            (root / "reports/norm_verify_article_conclusions.json").write_text(
                json.dumps({"revision": "test", "articles": [conclusion_row]}),
                encoding="utf-8",
            )
            n_file = root / "CnLawNational/N/Demo/S001.lean"
            n_file.parent.mkdir(parents=True)

            def write_n(rule_dict: dict, item_cnt: int = 1, norm_cnt: int = 1) -> None:
                expr = format_norm_expr(rule_dict)
                n_file.write_text(
                    "\n".join(
                        [
                            f'def i_0 : Item := ⟨⟨CnLawNational.S.Demo.S001.s_1, "1", some 0⟩, [{expr}], true⟩',
                            f"theorem item_count : items.length = {item_cnt} := by decide",
                            f"theorem norm_count : normCount items = {norm_cnt} := by decide",
                        ]
                    )
                    + "\n",
                    encoding="utf-8",
                )

            src_stub = {"law": "cn_99_001", "edition": "2020-01-01"}
            orig_root = tool.ROOT
            orig_source_map = tool._resolve_complete_source_map
            orig_loader = tool.load_pinned_law_articles
            try:
                tool.ROOT = root
                tool._resolve_complete_source_map = lambda _root: {}
                tool.load_pinned_law_articles = lambda lid, r=root, **kw: (src_stub, [art])

                def run(*cli_args: str) -> tuple[int, dict]:
                    out, err = io.StringIO(), io.StringIO()
                    with redirect_stdout(out), redirect_stderr(err):
                        rc = tool.main([*cli_args])
                    self.assertEqual(err.getvalue(), "")
                    return rc, json.loads(out.getvalue())

                write_n(good_rule, 1, 2)
                rc_full, full = run("--validate")
                rc_summary, summary = run("--validate", "--summary-only")
                self.assertEqual(rc_full, 1)
                self.assertEqual(rc_summary, 1)
                self.assertEqual(len(full["validations"]), 1)
                self.assertEqual(full["validations"], summary["validations"])
                self.assertEqual(full["articles"][0]["law"], "cn_99_001")
                self.assertNotIn("articles", summary)
                self.assertNotIn("mixed_gap_articles", summary)
                self.assertFalse(summary["validations"][0]["ok"])
                self.assertTrue(
                    any("norm_count" in e for e in summary["validations"][0]["errors"])
                )

                write_n(good_rule, 1, 1)
                rc_ok_full, ok_full = run("--validate")
                rc_ok_summary, ok_summary = run("--validate", "--summary-only")
                self.assertEqual(rc_ok_full, 0)
                self.assertEqual(rc_ok_summary, 0)
                self.assertEqual(ok_full["validations"], ok_summary["validations"])
            finally:
                tool.ROOT = orig_root
                tool._resolve_complete_source_map = orig_source_map
                tool.load_pinned_law_articles = orig_loader

    def test_validate_law_norms_detects_quote_mismatch_and_count_drift(self) -> None:
        meta = {
            "law_id": "cn_99_001",
            "module": "CnLawNational.S.Demo.S001",
            "effective_date": "2020-01-01",
            "sha256": "0" * 64,
        }
        art = Article(
            law_id="cn_99_001",
            article_no=1,
            header_raw="第一条",
            paragraphs=[
                Paragraph(para_no=1, text="当事人应当在五日内提交书面材料。", line_no=1),
                Paragraph(para_no=2, text="主管机关应当在三日内予以答复。", line_no=3),
            ],
            open_texture=[],
            source_file="demo.md",
            line_no=1,
        )
        good_rule = {
            "kind": "duty",
            "who": "当事人",
            "what": "在五日内提交书面材料",
            "cond": [],
            "exc": [],
            "when": "五日内",
            "amt": "",
            "scope": "",
            "quote": "当事人应当在五日内提交书面材料。",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "reports").mkdir(parents=True)
            (root / "reports/national_300_skeleton_index.json").write_text(
                json.dumps({"statutes": [meta]}),
                encoding="utf-8",
            )
            n_file = root / "CnLawNational/N/Demo/S001.lean"
            n_file.parent.mkdir(parents=True)

            def write_n(rule_dict: dict, item_cnt: int = 1, norm_cnt: int = 1) -> None:
                expr = format_norm_expr(rule_dict)
                n_file.write_text(
                    "\n".join(
                        [
                            f'def i_0 : Item := ⟨⟨CnLawNational.S.Demo.S001.s_1, "1", some 0⟩, [{expr}], true⟩',
                            f"theorem item_count : items.length = {item_cnt} := by decide",
                            f"theorem norm_count : normCount items = {norm_cnt} := by decide",
                        ]
                    )
                    + "\n",
                    encoding="utf-8",
                )

            src_stub = {"law": "cn_99_001", "edition": "2020-01-01"}
            orig_loader = tool.load_pinned_law_articles
            try:
                tool.load_pinned_law_articles = lambda lid, r=root, **kw: (src_stub, [art])

                write_n(good_rule, 1, 1)
                ok_res = tool.validate_law_norms("cn_99_001", root, source_map={})
                self.assertTrue(ok_res["ok"], ok_res["errors"])
                self.assertEqual((ok_res["items"], ok_res["norms"]), (1, 1))

                # Cross-paragraph quote must fail closed.
                cross_para = dict(good_rule, quote="主管机关应当在三日内予以答复。")
                write_n(cross_para, 1, 1)
                bad_quote = tool.validate_law_norms("cn_99_001", root, source_map={})
                self.assertFalse(bad_quote["ok"])
                self.assertTrue(any("quote_mismatch" in e for e in bad_quote["errors"]))

                # Stale norm_count theorem must fail closed.
                write_n(good_rule, 1, 2)
                bad_count = tool.validate_law_norms("cn_99_001", root, source_map={})
                self.assertFalse(bad_count["ok"])
                self.assertTrue(any("norm_count" in e for e in bad_count["errors"]))
            finally:
                tool.load_pinned_law_articles = orig_loader

    def test_live_pilot_laws_validate_and_cli_runs_cleanly(self) -> None:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = tool.main(["--laws", "cn_01_001", "cn_02_011", "cn_02_015", "--validate"])
        self.assertEqual(rc, 0, err.getvalue())
        payload = json.loads(out.getvalue())
        self.assertEqual(set(payload["by_bucket"].keys()), set(tool.BUCKETS))
        self.assertEqual(sum(payload["by_bucket"].values()), payload["pure_blocked_total"])
        self.assertEqual(payload["mixed_gap_total"], len(payload["mixed_gap_articles"]))
        self.assertEqual(len(payload["validations"]), 3)
        for v in payload["validations"]:
            self.assertTrue(v["ok"], v["errors"])


if __name__ == "__main__":
    unittest.main()
