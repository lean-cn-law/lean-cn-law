## 《海上交通安全法》第七十二条：海上险情报告义务

《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）第七十二条：船舶、海上设施、航空器及人员在海上遇险的，应当立即报告海上搜救中心，不得瞒报、谎报海上险情。船舶、海上设施、航空器及人员误发遇险报警信号的，除立即向海上搜救中心报告外，还应当采取必要措施消除影响。其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。

模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`，命名空间 `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`。与既有 `MaritimeTraffic` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第72条第1款 | 海上遇险 ∧ 立即报告海上搜救中心 ∧ 不得瞒报谎报 → 第72条第1款要求成立。 | `art72_distress_immediate_report_iff`, `art72_distress_immediate_report_negated_iff`, `art72_distress_immediate_report_edges` |
| 第72条第2款 | 误发遇险报警信号 ∧ 立即报告海上搜救中心 ∧ 采取必要措施消除影响 → 第72条第2款要求成立。 | `art72_false_alarm_report_iff`, `art72_false_alarm_report_negated_iff`, `art72_false_alarm_report_edges` |
| 第72条第3款 | 其他单位、个人发现或获悉海上险情 ∧ 立即报告海上搜救中心 → 第72条第3款要求成立。 | `art72_other_observer_report_iff`, `art72_other_observer_report_negated_iff`, `art72_other_observer_report_edges` |

**未纳入本模块。** 遇险、立即报告、瞒报谎报、误发信号及消除措施的具体认定，均由外部规范或事实核定。

**适用说明。** 第72条分三款核验，均为合取要件。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_005/articles/第072条.md`；全国覆盖登记见 [`data/semantic_coverage/maritime-distress-reporting.json`](../../../data/semantic_coverage/maritime-distress-reporting.json)。
