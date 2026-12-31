## 《反电信网络诈骗法》第三十条：经营者宣传警示、媒体宣传教育与举报处理

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者应当对从业人员和用户开展反电信网络诈骗宣传，在有关业务活动中对防范电信网络诈骗作出提示，对本领域新出现的电信网络诈骗手段及时向用户作出提醒，对非法买卖、出租、出借本人有关卡、账户、账号等被用于电信网络诈骗的法律责任作出警示。新闻、广播、电视、文化、互联网信息服务等单位，应当面向社会有针对性地开展反电信网络诈骗宣传教育。任何单位和个人有权举报电信网络诈骗活动，有关部门应当依法及时处理，对提供有效信息的举报人依照规定给予奖励和保护。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.PublicityReporting`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条第一款（经营者宣传警示） | 所列经营者或机构 ∧ 对从业人员和用户宣传 ∧ 业务活动提示 ∧ 新手段提醒 ∧ 非法卡账户账号法律责任警示 → 第30条第一款要求成立。 | `art30_operator_publicity_iff`, `art30_operator_publicity_negated_iff`, `art30_operator_publicity_edges` |
| 第30条第二款（媒体宣传教育） | 新闻、广播、电视、文化、互联网信息服务等单位 ∧ 面向社会有针对性地开展宣传教育 → 第30条第二款要求成立。 | `art30_media_education_iff`, `art30_media_education_negated_iff`, `art30_media_education_edges` |
| 第30条第三款（举报处理奖励保护） | 任何单位和个人 ∧ 举报 ∧ 有关部门依法及时处理 ∧ 对有效信息举报人奖励和保护 → 第30条第三款要求成立。 | `art30_reporting_iff`, `art30_reporting_negated_iff`, `art30_reporting_edges` |

**未纳入本模块。** “从业人员和用户”“新出现的电信网络诈骗手段”“非法买卖、出租、出借本人有关卡、账户、账号等”“媒体单位”“有效信息”“奖励和保护”的认定，均由外部规范或事实核定。

**适用说明。** 第30条三款为五、二、四要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-publicity-reporting.json`](../../../data/semantic_coverage/anti-telecom-fraud-publicity-reporting.json)。
