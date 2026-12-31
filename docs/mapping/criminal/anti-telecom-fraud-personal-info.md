## 《反电信网络诈骗法》第二十九条：个人信息保护与涉诈信息重点保护、来源查证

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：个人信息处理者应当依照《中华人民共和国个人信息保护法》等法律规定，规范个人信息处理，加强个人信息保护，建立个人信息被用于电信网络诈骗的防范机制。履行个人信息保护职责的部门、单位对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。公安机关办理电信网络诈骗案件，应当同时查证犯罪所利用的个人信息来源，依法追究相关人员和单位责任。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.PersonalInfo`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条第一款（个人信息处理者义务） | 个人信息处理者 ∧ 依照《个人信息保护法》等规定规范处理 ∧ 加强保护 ∧ 建立防范机制 → 第29条第一款要求成立。 | `art29_processor_obligations_iff`, `art29_processor_obligations_negated_iff`, `art29_processor_obligations_edges` |
| 第29条第二款第一句（重点保护） | 履行个人信息保护职责的部门、单位 ∧ 对可能被用于诈骗的个人信息实施重点保护 → 第29条第二款第一句要求成立。 | `art29_key_protection_iff`, `art29_key_protection_negated_iff`, `art29_key_protection_edges` |
| 第29条第二款第二句（来源查证追责） | 公安机关办理电信网络诈骗案件 ∧ 同时查证信息来源 ∧ 依法追究责任 → 第29条第二款第二句要求成立。 | `art29_source_verification_iff`, `art29_source_verification_negated_iff`, `art29_source_verification_edges` |

**未纳入本模块。** “个人信息处理者”“《个人信息保护法》等法律规定”“物流信息、交易信息、贷款信息、医疗信息、婚介信息等”“防范机制”“个人信息来源”的认定，均由外部规范或事实核定。

**适用说明。** 第29条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-personal-info.json`](../../../data/semantic_coverage/anti-telecom-fraud-personal-info.json)。
