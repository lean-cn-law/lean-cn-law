## 《民事诉讼法》第二百五十三条：查询财产与扣押、冻结、划拨、变价

《中华人民共和国民事诉讼法》（cn_09_003，2023 年修正，2024-01-01 施行）第二百五十三条：被执行人未按执行通知履行法律文书确定的义务，人民法院有权向有关单位查询被执行人的存款、债券、股票、基金份额等财产情况。人民法院有权根据不同情形扣押、冻结、划拨、变价被执行人的财产。人民法院查询、扣押、冻结、划拨、变价的财产不得超出被执行人应当履行义务的范围。人民法院决定扣押、冻结、划拨、变价财产，应当作出裁定，并发出协助执行通知书，有关单位必须办理。

模块 `CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl`，命名空间 `CnLaw.Semantics.Procedural.CivilProcedurePart2.PropertyInvestigationAndControl`。与既有 `CivilProcedurePart2` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第253条第1款 | 未按执行通知履行义务 ∧ 法院查询财产 ∧ 根据不同情形扣押冻结划拨变价 ∧ 不超出应履行义务范围 → 第253条第1款要求成立。 | `art253_investigation_and_control_iff`, `art253_investigation_and_control_negated_iff`, `art253_investigation_and_control_edges` |
| 第253条第2款 | 法院决定财产措施 ∧ 作出裁定 ∧ 发出协助执行通知书 ∧ 有关单位必须办理 → 第253条第2款要求成立。 | `art253_ruling_and_assistance_iff`, `art253_ruling_and_assistance_negated_iff`, `art253_ruling_and_assistance_edges` |

**未纳入本模块。** 履行通知、财产查询与控制措施、范围限度及裁定、协助执行程序的具体认定，均由外部规范或事实核定。

**适用说明。** 第253条分两款核验，均为四要件合取。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_003/articles/第253条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-procedure-property-investigation-control.json`](../../../data/semantic_coverage/civil-procedure-property-investigation-control.json)。
