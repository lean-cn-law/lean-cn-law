## 《刑法》第四百二十条：军人违反职责罪的定义

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十条：军人违反职责，危害国家军事利益，依照法律应当受刑罚处罚的行为，是军人违反职责罪。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDutyViolationDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalMilitaryDutyViolation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第420条（军人违反职责罪的定义） | 军人违反职责 ∧ 危害国家军事利益 ∧ 依照法律应当受刑罚处罚 → 是军人违反职责罪。 | `art420_definition_iff`, `art420_definition_negated_iff`, `art420_definition_edges` |

**未纳入本模块。** “军人”“违反职责”“危害国家军事利益”“依照法律应当受刑罚处罚”的认定，本章各具体犯罪（第421条至第451条）的构成要件，均由外部规范或事实核定。

**适用说明。** 第420条定义要件为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDutyViolationDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDutyViolationDefinitionCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第420条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-military-duty-violation-definition.json`](../../../data/semantic_coverage/criminal-military-duty-violation-definition.json)。
