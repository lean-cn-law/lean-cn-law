## 《反电信网络诈骗法》第二十一条：互联网服务真实身份信息要求与不得提供服务

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：电信业务经营者、互联网服务提供者为用户提供下列服务，在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息，用户不提供真实身份信息的，不得提供服务：（一）提供互联网接入服务；（二）提供网络代理等网络地址转换服务；（三）提供互联网域名注册、服务器托管、空间租用、云服务、内容分发服务；（四）提供信息、软件发布服务，或者提供即时通讯、网络交易、网络游戏、网络直播发布、广告推广服务。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.InternetIdentity`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条第一款（真实身份信息要求） | 电信业务经营者、互联网服务提供者 ∧ 提供下列服务 ∧ 签订协议或确认服务时依法要求用户提供真实身份信息 → 第21条第一款要求成立。 | `art21_real_identity_requirement_iff`, `art21_real_identity_requirement_negated_iff`, `art21_real_identity_requirement_edges` |
| 第21条第一款第二句（不提供不得服务） | 用户不提供真实身份信息 ∧ 不得提供服务 → 第21条禁止要求成立。 | `art21_no_service_without_identity_iff`, `art21_no_service_without_identity_negated_iff`, `art21_no_service_without_identity_edges` |
| 第21条（一）至（四）服务范围 | （一）至（四）任一成立 → 属于下列服务。 | `art21_service_categories_iff`, `art21_service_categories_negated_iff`, `art21_service_categories_edges` |

**未纳入本模块。** 各类互联网服务与“真实身份信息”的具体认定，均由外部规范或事实核定。

**适用说明。** 第21条要求、禁止为合取结构，四类服务范围为择一。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-internet-identity.json`](../../../data/semantic_coverage/anti-telecom-fraud-internet-identity.json)。
