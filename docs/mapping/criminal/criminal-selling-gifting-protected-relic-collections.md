## 《刑法》第三百二十七条：非法出售、私赠文物藏品罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十七条：违反文物保护法规，国有博物馆、图书馆等单位将国家保护的文物藏品出售或者私自送给非国有单位或者个人的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingProtectedRelicCollectionsCrime` · 命名空间 `CnLaw.Semantics.CriminalSellingGiftingProtectedRelicCollections`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第327条（构成要件） | 违反文物保护法规 ∧ 国有博物馆、图书馆等单位 ∧ （将国家保护的文物藏品出售 ∨ 私自送给非国有单位或者个人） → 构成要件成立。 | `art327_elements_iff`, `art327_elements_negated_iff`, `art327_elements_edges` |
| 第327条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役与对单位判处的罚金不在本模型。 | `art327_fixed_term_bounds_iff`, `art327_fixed_term_bounds_negated_iff`, `art327_fixed_term_bounds_edges` |

**未纳入本模块。** “文物保护法规”“国有博物馆、图书馆等单位”“国家保护的文物藏品”“非国有单位或者个人”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**要件核验。** 违反法规或单位主体任一项被否定，或出售与私赠两项均被否定，结果为否定。前两项成立时，出售与私赠至少一项成立即可，另一项未定也不影响结果。其余情形为未定。模型仅在私赠分支写入受领方限制，出售分支的买方范围留待法学复核。

**适用说明。** 第327条主体限于国有博物馆、图书馆等单位，对单位判处罚金并对直接负责的主管人员和其他直接责任人员处刑；构成要件为“违反文物保护法规 ∧ 单位主体 ∧ （出售 ∨ 私自送给非国有单位或者个人）”；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingProtectedRelicCollectionsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（见对应提交的 CI）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingProtectedRelicCollectionsCrime.lean --check-downstream --max-mutants-per-module 0`（生成 27 个候选，选取 27 个，实测 27 个，全部有效且均被拦截）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第327条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-selling-gifting-protected-relic-collections.json`](../../../data/semantic_coverage/criminal-selling-gifting-protected-relic-collections.json)。
