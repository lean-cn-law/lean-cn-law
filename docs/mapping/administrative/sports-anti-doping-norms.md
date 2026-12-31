## 《体育法》第五十五条：国务院体育行政部门制定反兴奋剂规范

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五十五条：国务院体育行政部门负责制定反兴奋剂规范。

模块 `CnLaw.Semantics.Administrative.Sports.AntiDopingNorms`，命名空间 `CnLaw.Semantics.Administrative.Sports.AntiDopingNorms`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第55条（反兴奋剂规范） | 国务院体育行政部门 ∧ 负责制定反兴奋剂规范 → 第55条要求成立。 | `art55_anti_doping_norms_iff`, `art55_anti_doping_norms_negated_iff`, `art55_anti_doping_norms_edges` |

**未纳入本模块。** 反兴奋剂规范内容的认定，由外部规范或事实核定。

**适用说明。** 第55条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingNorms`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingNorms.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第055条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-anti-doping-norms.json`](../../../data/semantic_coverage/sports-anti-doping-norms.json)。
