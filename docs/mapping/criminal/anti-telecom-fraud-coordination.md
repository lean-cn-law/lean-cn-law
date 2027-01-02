## 《反电信网络诈骗法》第七条：部门单位密切协作与专业队伍建设

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：有关部门、单位在反电信网络诈骗工作中应当密切协作，实现跨行业、跨地域协同配合、快速联动，加强专业队伍建设，有效打击治理电信网络诈骗活动。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Coordination`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（密切协作与专业队伍建设） | 有关部门、单位 ∧ 密切协作 ∧ 实现跨行业、跨地域协同配合、快速联动 ∧ 加强专业队伍建设 ∧ 有效打击治理电信网络诈骗活动 → 第7条要求成立。 | `art7_coordination_iff`, `art7_coordination_negated_iff`, `art7_coordination_edges` |

**未纳入本模块。** “有关部门、单位”“密切协作”“跨行业、跨地域协同配合、快速联动”“专业队伍建设”“有效打击治理”的认定，均由外部规范或事实核定。

**适用说明。** 第7条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-coordination.json`](../../../data/semantic_coverage/anti-telecom-fraud-coordination.json)。
