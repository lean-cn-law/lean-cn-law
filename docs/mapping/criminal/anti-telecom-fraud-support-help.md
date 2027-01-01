## 《反电信网络诈骗法》第二十五条：禁止为电信网络诈骗提供支持帮助与经营者监测处置义务

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助：（一）出售、提供个人信息；（二）帮助他人通过虚拟货币交易等方式洗钱；（三）其他为电信网络诈骗活动提供支持或者帮助的行为。电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置：（一）提供互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务；（二）提供信息发布或者搜索、广告推广、引流推广等网络推广服务；（三）提供应用程序、网站等网络技术、产品的制作、维护服务；（四）提供支付结算服务。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.SupportHelp`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条第一款（禁止支持帮助） | 任何单位和个人 ∧ 为他人实施电信网络诈骗活动提供支持或者帮助 ∧ 属于所列支持帮助之一 → 第25条第一款禁止要求成立。 | `art25_prohibited_support_iff`, `art25_prohibited_support_negated_iff`, `art25_prohibited_support_edges` |
| 第25条第一款（一）至（三）范围 | 出售提供个人信息 ∨ 帮助虚拟货币交易洗钱等 ∨ 其他支持帮助行为 → 属于所列支持帮助。 | `art25_support_categories_iff`, `art25_support_categories_negated_iff`, `art25_support_categories_edges` |
| 第25条第二款（经营者合理注意与监测处置） | 电信业务经营者、互联网服务提供者 ∧ 依照国家有关规定履行合理注意义务 ∧ 对利用下列业务从事涉诈支持帮助活动监测识别处置 ∧ 业务属于所列类别 → 第25条第二款要求成立。 | `art25_reasonable_care_iff`, `art25_reasonable_care_negated_iff`, `art25_reasonable_care_edges` |
| 第25条第二款（一）至（四）业务范围 | 网络资源服务 ∨ 网络推广服务 ∨ 网络技术产品服务 ∨ 支付结算服务 → 属于所列业务。 | `art25_covered_business_categories_iff`, `art25_covered_business_categories_negated_iff`, `art25_covered_business_categories_edges` |

**未纳入本模块。** “出售、提供个人信息”“虚拟货币交易等方式洗钱”“合理注意义务”“网络资源服务”“网络推广服务”“网络技术、产品的制作、维护服务”“支付结算服务”的认定，均由外部规范或事实核定。

**适用说明。** 第25条禁止行为、经营者义务为合取结构，两款三类/四类范围均为择一。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-support-help.json`](../../../data/semantic_coverage/anti-telecom-fraud-support-help.json)。
