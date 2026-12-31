## 《反电信网络诈骗法》第九条：电话用户真实身份信息登记与代理商实名制管理

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：电信业务经营者应当依法全面落实电话用户真实身份信息登记制度。基础电信企业和移动通信转售企业应当承担对代理商落实电话用户实名制管理责任，在协议中明确代理商实名制登记的责任和有关违约处置措施。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.RealNameRegistration`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条第一款（实名登记） | 电信业务经营者 ∧ 依法全面落实电话用户真实身份信息登记制度 → 第9条第一款要求成立。 | `art9_real_name_registration_iff`, `art9_real_name_registration_negated_iff`, `art9_real_name_registration_edges` |
| 第9条第二款（代理商管理） | 基础电信企业和移动通信转售企业 ∧ 承担对代理商实名制管理责任 ∧ 在协议中明确代理商责任和违约处置措施 → 第9条第二款要求成立。 | `art9_agent_management_iff`, `art9_agent_management_negated_iff`, `art9_agent_management_edges` |

**未纳入本模块。** “电信业务经营者”“电话用户真实身份信息登记制度”“基础电信企业和移动通信转售企业”“代理商”“违约处置措施”的认定，均由外部规范或事实核定。

**适用说明。** 第9条第一款为二要件合取，第二款为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-real-name-registration.json`](../../../data/semantic_coverage/anti-telecom-fraud-real-name-registration.json)。
