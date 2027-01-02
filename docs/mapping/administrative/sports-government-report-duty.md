## 《体育法》第一百零八条：地方人民政府报告义务

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百零八条：县级以上地方人民政府每届任期内至少向本级人民代表大会或者其常务委员会报告一次全民健身、青少年和学校体育工作。

模块 `CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty`，命名空间 `CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第108条（报告义务） | 向本级人大或其常委会报告 ∧ 每届任期内至少一次报告全民健身、青少年和学校体育工作 → 第108条要求成立。 | `art108_government_report_duty_iff`, `art108_government_report_duty_negated_iff`, `art108_government_report_duty_edges` |

**未纳入本模块。** 报告对象、频次与事项的具体认定，均由外部规范或事实核定。

**适用说明。** 第108条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第108条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-government-report-duty.json`](../../../data/semantic_coverage/sports-government-report-duty.json)。
