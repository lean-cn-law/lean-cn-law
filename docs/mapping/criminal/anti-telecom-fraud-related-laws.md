## 《反电信网络诈骗法》第四十九条：相关法律的适用

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.RelatedLaws`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第49条（相关法律适用） | 涉及反电信网络诈骗工作有关管理和责任制度 ∧ 本法没有规定 ∧ 适用相关法律规定 → 第49条要求成立。 | `art49_related_laws_iff`, `art49_related_laws_negated_iff`, `art49_related_laws_edges` |

**未纳入本模块。** “反电信网络诈骗工作涉及的有关管理和责任制度”“本法没有规定”“相关法律规定”的认定，均由外部规范或事实核定。

**适用说明。** 第49条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第049条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-related-laws.json`](../../../data/semantic_coverage/anti-telecom-fraud-related-laws.json)。
