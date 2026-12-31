## 《刑法》第二百一十八条：销售侵权复制品罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十八条：以营利为目的，销售明知是本法第二百一十七条规定的侵权复制品，违法所得数额巨大或者有其他严重情节的，处五年以下有期徒刑，并处或者单处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.InfringingCopiesSaleCrime` · 命名空间 `CnLaw.Semantics.CriminalInfringingCopiesSale`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第218条（构成要件） | 以营利为目的 ∧ 销售明知是第217条规定的侵权复制品 ∧ 违法所得数额巨大或者有其他严重情节 → 构成要件成立。 | `art218_elements_iff`, `art218_elements_negated_iff`, `art218_elements_edges` |
| 第218条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；罚金不在本模型。 | `art218_fixed_term_bounds_iff`, `art218_fixed_term_bounds_negated_iff`, `art218_fixed_term_bounds_edges` |

**未纳入本模块。** “以营利为目的”“明知”“第217条规定的侵权复制品”“违法所得数额巨大或者有其他严重情节”的认定，罚金，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第218条构成要件为三要件合取；有期徒刑月数依第45条与第99条核定（6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfringingCopiesSaleCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfringingCopiesSaleCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第218条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-infringing-copies-sale.json`](../../../data/semantic_coverage/criminal-infringing-copies-sale.json)。
