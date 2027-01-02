## 《反电信网络诈骗法》第一条：立法目的

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：为了预防、遏制和惩治电信网络诈骗活动，加强反电信网络诈骗工作，保护公民和组织的合法权益，维护社会稳定和国家安全，根据宪法，制定本法。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Purpose`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 预防、遏制和惩治电信网络诈骗活动 ∧ 加强反电信网络诈骗工作 ∧ 保护公民和组织的合法权益 ∧ 维护社会稳定和国家安全 → 第1条立法目的组合成立。 | `art1_legislative_purpose_iff`, `art1_legislative_purpose_negated_iff`, `art1_legislative_purpose_edges` |

**未纳入本模块。** 各立法目的的具体内涵与衡量标准的认定，均由外部规范或事实核定。

**适用说明。** 第1条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-purpose.json`](../../../data/semantic_coverage/anti-telecom-fraud-purpose.json)。
