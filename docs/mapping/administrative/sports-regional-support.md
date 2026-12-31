## 《体育法》第七条：扶持特定地区体育事业发展

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第七条：国家采取财政支持、帮助建设体育设施等措施，扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展。

模块 `CnLaw.Semantics.Administrative.Sports.RegionalSupport`，命名空间 `CnLaw.Semantics.Administrative.Sports.RegionalSupport`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（扶持特定地区） | 国家采取财政支持、帮助建设体育设施等措施 ∧ 扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展 → 第7条要求成立。 | `art7_regional_support_iff`, `art7_regional_support_negated_iff`, `art7_regional_support_edges` |

**未纳入本模块。** “财政支持、帮助建设体育设施等措施”与“革命老区、民族地区、边疆地区、经济欠发达地区”的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第7条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.RegionalSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RegionalSupport.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-regional-support.json`](../../../data/semantic_coverage/sports-regional-support.json)。
