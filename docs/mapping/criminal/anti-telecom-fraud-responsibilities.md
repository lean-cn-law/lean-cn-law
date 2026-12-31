## 《反电信网络诈骗法》第六条：各方职责与主体责任

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：国务院建立反电信网络诈骗工作机制，统筹协调打击治理工作。地方各级人民政府组织领导本行政区域内反电信网络诈骗工作，确定反电信网络诈骗目标任务和工作机制，开展综合治理。公安机关牵头负责反电信网络诈骗工作，金融、电信、网信、市场监管等有关部门依照职责履行监管主体责任，负责本行业领域反电信网络诈骗工作。人民法院、人民检察院发挥审判、检察职能作用，依法防范、惩治电信网络诈骗活动。电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Responsibilities`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第一款（国务院工作机制） | 建立工作机制 ∧ 统筹协调打击治理工作 → 第6条第一款要求成立。 | `art6_state_council_mechanism_iff`, `art6_state_council_mechanism_negated_iff`, `art6_state_council_mechanism_edges` |
| 第6条第二款（地方各级政府） | 组织领导本行政区域内工作 ∧ 确定目标任务和工作机制 ∧ 开展综合治理 → 第6条第二款要求成立。 | `art6_local_government_iff`, `art6_local_government_negated_iff`, `art6_local_government_edges` |
| 第6条第三款（公安机关牵头与部门监管） | 公安机关牵头负责 ∧ 有关部门依照职责履行监管主体责任 ∧ 负责本行业领域工作 → 第6条第三款要求成立。 | `art6_public_security_lead_iff`, `art6_public_security_lead_negated_iff`, `art6_public_security_lead_edges` |
| 第6条第四款（法院检察院职能） | 发挥审判、检察职能作用 ∧ 依法防范、惩治电信网络诈骗活动 → 第6条第四款要求成立。 | `art6_courts_and_procuratorates_iff`, `art6_courts_and_procuratorates_negated_iff`, `art6_courts_and_procuratorates_edges` |
| 第6条第五款（相关经营者主体责任） | 属于四类经营者 ∧ 承担风险防控责任 ∧ 建立内部控制机制和安全责任制度 ∧ 加强新业务涉诈风险安全评估 → 第6条第五款要求成立。 | `art6_business_operator_responsibility_iff`, `art6_business_operator_responsibility_negated_iff`, `art6_business_operator_responsibility_edges` |

**未纳入本模块。** “工作机制”“目标任务”“监管主体责任”“本行业领域”“风险防控责任”“内部控制机制和安全责任制度”“新业务涉诈风险安全评估”的认定，均由外部规范或事实核定。

**适用说明。** 第6条五款分别为二、三、三、二、四要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-responsibilities.json`](../../../data/semantic_coverage/anti-telecom-fraud-responsibilities.json)。
