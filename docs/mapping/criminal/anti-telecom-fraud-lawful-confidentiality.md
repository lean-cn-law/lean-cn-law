## 《反电信网络诈骗法》第五条：依法进行与保密义务

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：反电信网络诈骗工作应当依法进行，维护公民和组织的合法权益。有关部门和单位、个人应当对在反电信网络诈骗工作过程中知悉的国家秘密、商业秘密和个人隐私、个人信息予以保密。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.LawfulConfidentiality`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条第一款（依法进行） | 反电信网络诈骗工作依法进行 ∧ 维护公民和组织的合法权益 → 第5条第一款要求成立。 | `art5_lawful_conduct_iff`, `art5_lawful_conduct_negated_iff`, `art5_lawful_conduct_edges` |
| 第5条第二款（保密义务） | 有关部门和单位、个人 ∧ 知悉国家秘密、商业秘密和个人隐私、个人信息 ∧ 予以保密 → 第5条第二款要求成立。 | `art5_confidentiality_iff`, `art5_confidentiality_negated_iff`, `art5_confidentiality_edges` |

**未纳入本模块。** “依法进行”“合法权益”“国家秘密、商业秘密和个人隐私、个人信息”的认定，均由外部规范或事实核定。

**适用说明。** 第5条第一款为二要件合取，第二款为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-lawful-confidentiality.json`](../../../data/semantic_coverage/anti-telecom-fraud-lawful-confidentiality.json)。
