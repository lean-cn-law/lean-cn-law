## 《刑法》第三百八十一条：战时拒绝军事征收、征用罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百八十一条：战时拒绝军事征收、征用，情节严重的，处三年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeExpropriationRefusalCrime` · 命名空间 `CnLaw.Semantics.CriminalWartimeExpropriationRefusal`。

第381条属于分则第七章（危害国防利益罪）。本模块导入既有 [`art381RefuseRequisitionModel`](../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean)，该模型单独核验战时条件，输出含拘役的 0–36 个月合并量刑带。联合定理 `art377_and_art381_wartime_only_gates_iff` 在[覆盖分片](../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json)中登记于第377条。本模块区分两种战时拒绝行为，用三值判断要件，仅就有期徒刑核验 6–36 个月的范围。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第381条（构成要件） | （战时拒绝军事征收 ∨ 战时拒绝军事征用） ∧ 情节严重 → 构成要件成立。 | `art381_elements_iff`, `art381_elements_negated_iff`, `art381_elements_edges` |
| 第381条（同条模型对照） | 在同一组战时、拒绝行为与情节事实下，本模型要件成立当且仅当既有模型输出合并量刑带。既有模型的 `none` 同时涵盖否定和未定。 | `art381_elements_iff_existing_band` |
| 第381条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art381_fixed_term_bounds_iff`, `art381_fixed_term_bounds_negated_iff`, `art381_fixed_term_bounds_edges` |

**未纳入本模块。** “战时”“军事征收”“军事征用”“拒绝”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第381条构成要件为“（战时拒绝军事征收 ∨ 战时拒绝军事征用） ∧ 情节严重”；法定刑为三年以下有期徒刑或者拘役；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeExpropriationRefusalCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（见对应提交的 CI）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeExpropriationRefusalCrime.lean --check-downstream`（生成 23 个候选：23 有效、0 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第381条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-wartime-expropriation-refusal.json`](../../../data/semantic_coverage/criminal-wartime-expropriation-refusal.json)。
