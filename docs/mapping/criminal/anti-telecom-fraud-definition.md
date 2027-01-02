## 《反电信网络诈骗法》第二条：电信网络诈骗的定义

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：本法所称电信网络诈骗，是指以非法占有为目的，利用电信网络技术手段，通过远程、非接触等方式，诈骗公私财物的行为。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Definition`。与既有 `AntiTelecomFraud/AccountOpening`、`AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（电信网络诈骗定义） | 以非法占有为目的 ∧ 利用电信网络技术手段 ∧ 通过远程、非接触等方式 ∧ 诈骗公私财物 → 第2条电信网络诈骗定义成立。 | `art2_telecom_fraud_definition_iff`, `art2_telecom_fraud_definition_negated_iff`, `art2_telecom_fraud_definition_edges` |

**未纳入本模块。** “非法占有为目的”“电信网络技术手段”“远程、非接触等方式”“诈骗公私财物”的认定，均由外部规范或事实核定。

**适用说明。** 第2条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-definition.json`](../../../data/semantic_coverage/anti-telecom-fraud-definition.json)。
