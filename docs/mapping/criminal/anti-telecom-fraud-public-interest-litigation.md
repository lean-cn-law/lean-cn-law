## 《反电信网络诈骗法》第四十七条：人民检察院提起公益诉讼

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：人民检察院在履行反电信网络诈骗职责中，对于侵害国家利益和社会公共利益的行为，可以依法向人民法院提起公益诉讼。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.PublicInterestLitigation`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第47条（人民检察院公益诉讼） | 人民检察院 ∧ 在履行反电信网络诈骗职责中 ∧ 侵害国家利益和社会公共利益的行为 ∧ 可以依法提起公益诉讼 → 第47条要求成立。 | `art47_public_interest_litigation_iff`, `art47_public_interest_litigation_negated_iff`, `art47_public_interest_litigation_edges` |

**未纳入本模块。** “人民检察院”“履行反电信网络诈骗职责中”“侵害国家利益和社会公共利益”“依法提起公益诉讼”的认定，均由外部规范或事实核定。

**适用说明。** 第47条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第047条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-public-interest-litigation.json`](../../../data/semantic_coverage/anti-telecom-fraud-public-interest-litigation.json)。
