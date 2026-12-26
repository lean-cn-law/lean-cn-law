"""工会法分片登记与公报勘误语料的只读回归校验。

#3625 起新增语料登记迁到 corpus/manifest.d/，共享 fetch_corpus / corpus_sources
按上游版本维护；因此本测试不再导入旧的勘误还原钩子，只核对分片元数据与语料
实际字节/内容一致，确保公报勘误后的正文在后续同步中不被丢弃。
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from corpus_manifest import load_corpus_manifest

CORPUS_ID = "trade_union_law"
CORPUS_PATH = ROOT / "corpus" / f"{CORPUS_ID}.md"
SHARD_PATH = ROOT / "corpus" / "manifest.d" / f"{CORPUS_ID}.json"
BODY_SEPARATOR = b"<!-- INFO END -->\n\n"
OLD = "企业、事业单位应当依法办理。"
NEW = "企业、事业单位、社会组织应当依法办理。"


class CorpusShardTests(unittest.TestCase):
    def test_shard_metadata_matches_corpus_bytes(self):
        self.assertTrue(SHARD_PATH.is_file(), "缺少 corpus/manifest.d/trade_union_law.json")
        shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
        self.assertEqual(shard["id"], CORPUS_ID)
        self.assertEqual(shard["local_file"], f"corpus/{CORPUS_ID}.md")
        self.assertEqual(shard["module_name"], "TradeUnionLaw")
        raw = CORPUS_PATH.read_bytes()
        text = raw.decode("utf-8")
        self.assertEqual(shard["sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(shard["bytes"], len(raw))
        self.assertEqual(shard["lines"], len(text.splitlines()))

    def test_merged_manifest_contains_shard_without_central_entry(self):
        merged = load_corpus_manifest(ROOT)
        entries = [e for e in merged["corpora"] if e["id"] == CORPUS_ID]
        self.assertEqual(len(entries), 1)
        self.assertEqual(entries[0]["local_file"], f"corpus/{CORPUS_ID}.md")
        central = json.loads((ROOT / "corpus" / "manifest.json").read_text(encoding="utf-8"))
        central_ids = {e["id"] for e in central.get("corpora", [])}
        self.assertNotIn(CORPUS_ID, central_ids, "新语料不得再追加到中央 manifest.json")

    def test_header_records_gazette_basis_and_review_flag(self):
        raw = CORPUS_PATH.read_bytes()
        metadata, separator, _body = raw.partition(BODY_SEPARATOR)
        self.assertTrue(separator, "语料缺少 INFO END 分隔标记")
        header = metadata.decode("utf-8")
        for fragment in ("2022 年第 1 号", "总号第 355 号", "第 139 页", "needs-legal-review"):
            self.assertIn(fragment, header)

    def test_corpus_holds_corrected_text_exactly_once(self):
        text = CORPUS_PATH.read_text(encoding="utf-8")
        self.assertEqual(text.count(NEW), 1, "语料必须恰好含勘误后文本一次")
        self.assertEqual(text.count(OLD), 0, "语料不得残留勘误前文本")


if __name__ == "__main__":
    unittest.main()
