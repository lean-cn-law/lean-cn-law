## 《国籍法》第七条：外国人加入中国国籍的条件

《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）第七条：外国人或无国籍人，愿意遵守中国宪法和法律，并具有下列条件之一的，可以经申请批准加入中国国籍：一、中国人的近亲属；二、定居在中国的；三、有其它正当理由。

模块 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`，命名空间 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`。与既有 `Nationality` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（入籍条件） | 外国人或无国籍人 ∧ 愿意遵守中国宪法和法律 ∧ 三条件之一 ∧ 申请获批 → 第7条要求成立。 | `art7_naturalization_conditions_iff`, `art7_naturalization_conditions_negated_iff`, `art7_naturalization_conditions_edges` |

**未纳入本模块。** 外国人身份、遵守意愿、亲属/定居等三条件与批准的具体认定，均由外部规范或事实核定。

**适用说明。** 第7条为四要件合取，三条件按“之一”整体核定。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_005/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/nationality-naturalization-conditions.json`](../../../data/semantic_coverage/nationality-naturalization-conditions.json)。
