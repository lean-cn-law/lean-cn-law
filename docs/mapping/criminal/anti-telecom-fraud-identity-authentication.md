## 《反电信网络诈骗法》第三十三条：国家网络身份认证公共服务建设与涉诈异常账号重新核验

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：国家推进网络身份认证公共服务建设，支持个人、企业自愿使用，电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者对存在涉诈异常的电话卡、银行账户、支付账户、互联网账号，可以通过国家网络身份认证公共服务对用户身份重新进行核验。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.IdentityAuthentication`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条第一句（公共服务建设） | 国家推进网络身份认证公共服务建设 ∧ 支持个人、企业自愿使用 → 第33条第一句要求成立。 | `art33_public_service_construction_iff`, `art33_public_service_construction_negated_iff`, `art33_public_service_construction_edges` |
| 第33条第二句（通过服务重新核验） | 所列经营者或机构 ∧ 存在涉诈异常卡账户账号 ∧ 通过国家服务重新核验 → 第33条第二句权限成立。 | `art33_reverification_via_public_service_iff`, `art33_reverification_via_public_service_negated_iff`, `art33_reverification_via_public_service_edges` |

**未纳入本模块。** “国家网络身份认证公共服务”“自愿使用”“涉诈异常的电话卡、银行账户、支付账户、互联网账号”的认定，均由外部规范或事实核定。

**适用说明。** 第33条两句为二要件、三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-identity-authentication.json`](../../../data/semantic_coverage/anti-telecom-fraud-identity-authentication.json)。
