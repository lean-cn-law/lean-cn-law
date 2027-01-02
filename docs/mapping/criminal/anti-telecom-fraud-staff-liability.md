## 《反电信网络诈骗法》第四十五条：工作人员滥用职权、玩忽职守、徇私舞弊的刑事责任

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：反电信网络诈骗工作有关部门、单位的工作人员滥用职权、玩忽职守、徇私舞弊，或者有其他违反本法规定行为，构成犯罪的，依法追究刑事责任。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.StaffLiability`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第45条（工作人员刑事责任） | 有关部门、单位工作人员 ∧ 滥用职权、玩忽职守、徇私舞弊或者有其他违反本法规定行为 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 第45条要求成立。 | `art45_staff_liability_iff`, `art45_staff_liability_negated_iff`, `art45_staff_liability_edges` |

**未纳入本模块。** “有关部门、单位的工作人员”“滥用职权、玩忽职守、徇私舞弊”“其他违反本法规定行为”“构成犯罪”的认定，均由外部规范或事实核定。

**适用说明。** 第45条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第045条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-staff-liability.json`](../../../data/semantic_coverage/anti-telecom-fraud-staff-liability.json)。
