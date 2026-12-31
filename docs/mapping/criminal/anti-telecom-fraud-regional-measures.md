## 《反电信网络诈骗法》第三十五条：特定地区临时风险防范措施

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：经国务院反电信网络诈骗工作机制决定或者批准，公安、金融、电信等部门对电信网络诈骗活动严重的特定地区，可以依照国家有关规定采取必要的临时风险防范措施。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.RegionalMeasures`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条（特定地区临时风险防范措施） | 经国务院反电信网络诈骗工作机制决定或者批准 ∧ 公安、金融、电信等部门 ∧ 诈骗活动严重的特定地区 ∧ 依国家规定采取必要的临时风险防范措施 → 第35条要求成立。 | `art35_regional_measures_iff`, `art35_regional_measures_negated_iff`, `art35_regional_measures_edges` |

**未纳入本模块。** “国务院反电信网络诈骗工作机制”“电信网络诈骗活动严重的特定地区”“临时风险防范措施”的认定，均由外部规范或事实核定。

**适用说明。** 第35条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-regional-measures.json`](../../../data/semantic_coverage/anti-telecom-fraud-regional-measures.json)。
