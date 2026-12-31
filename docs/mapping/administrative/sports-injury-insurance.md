## 《体育法》第三十三条：学生体育活动意外伤害保险与安全风险防控

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第三十三条：国家建立健全学生体育活动意外伤害保险机制。教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控。

模块 `CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条（意外伤害保险与安全风险防控） | 国家建立健全学生体育活动意外伤害保险机制 ∧ 教育行政部门和学校做好安全管理和运动伤害风险防控 → 第33条要求成立。 | `art33_sports_injury_insurance_iff`, `art33_sports_injury_insurance_negated_iff`, `art33_sports_injury_insurance_edges` |

**未纳入本模块。** 意外伤害保险机制及安全管理、风险防控的具体认定，均由外部规范或事实核定。

**适用说明。** 第33条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-injury-insurance.json`](../../../data/semantic_coverage/sports-injury-insurance.json)。
