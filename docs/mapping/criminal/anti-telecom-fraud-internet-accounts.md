## 《反电信网络诈骗法》第二十二条：涉诈异常互联网账号重新核验与关联账号处置

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：互联网服务提供者对监测识别的涉诈异常账号应当重新核验，根据国家有关规定采取限制功能、暂停服务等处置措施。互联网服务提供者应当根据公安机关、电信主管部门要求，对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验，根据风险情况，采取限期改正、限制功能、暂停使用、关闭账号、禁止重新注册等处置措施。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.InternetAccounts`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条第一款（异常账号重新核验） | 互联网服务提供者 ∧ 监测识别的涉诈异常账号 ∧ 重新核验 ∧ 根据国家有关规定采取限制功能、暂停服务等处置措施 → 第22条第一款要求成立。 | `art22_abnormal_account_reverification_iff`, `art22_abnormal_account_reverification_negated_iff`, `art22_abnormal_account_reverification_edges` |
| 第22条第二款（关联账号核验处置） | 互联网服务提供者 ∧ 根据公安机关、电信主管部门要求 ∧ 对涉案及异常电话卡关联互联网账号核验 ∧ 根据风险情况采取处置措施 → 第22条第二款要求成立。 | `art22_associated_account_verification_iff`, `art22_associated_account_verification_negated_iff`, `art22_associated_account_verification_edges` |

**未纳入本模块。** “涉诈异常账号”“国家有关规定”“公安机关、电信主管部门要求”“关联注册的有关互联网账号”“风险情况”的认定，均由外部规范或事实核定。

**适用说明。** 第22条两款均为四要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-internet-accounts.json`](../../../data/semantic_coverage/anti-telecom-fraud-internet-accounts.json)。
