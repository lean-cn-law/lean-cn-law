## 《体育法》第五十四条：反兴奋剂制度与综合治理

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五十四条：国家建立健全反兴奋剂制度。县级以上人民政府体育行政部门会同卫生健康、教育、公安、工信、商务、药品监管、交通运输、海关、农业、市场监管等部门，对兴奋剂问题实施综合治理。

模块 `CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`，命名空间 `CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第54条第1款 | 国家建立健全反兴奋剂制度 → 第54条要求成立。 | `art54_anti_doping_governance_iff`, `art54_anti_doping_governance_negated_iff`, `art54_anti_doping_governance_edges` |
| 第54条第2款（supporting） | 县级以上人民政府体育行政部门会同有关部门对兴奋剂问题实施综合治理；条号款号由定理固定。 | `art54_anti_doping_governance_iff`, `art54_supporting_provision` |

**未纳入本模块。** 反兴奋剂制度与综合治理的具体认定，均由外部规范或事实核定。

**适用说明。** 第54条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第054条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-anti-doping-governance.json`](../../../data/semantic_coverage/sports-anti-doping-governance.json)。
