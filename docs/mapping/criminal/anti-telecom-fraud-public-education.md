## 《反电信网络诈骗法》第八条：反电信网络诈骗宣传教育与单位、个人防范义务

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：各级人民政府和有关部门应当加强反电信网络诈骗宣传，普及相关法律和知识，提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。教育行政、市场监管、民政等有关部门和村民委员会、居民委员会，应当结合电信网络诈骗受害群体的分布等特征，加强对老年人、青少年等群体的宣传教育，增强反电信网络诈骗宣传教育的针对性、精准性，开展反电信网络诈骗宣传教育进学校、进企业、进社区、进农村、进家庭等活动。各单位应当加强内部防范电信网络诈骗工作，对工作人员开展防范电信网络诈骗教育；个人应当加强电信网络诈骗防范意识。单位、个人应当协助、配合有关部门依照本法规定开展反电信网络诈骗工作。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.PublicEducation`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条第一款（政府宣传普及） | 各级政府及有关部门 ∧ 加强宣传 ∧ 普及法律知识 ∧ 提高公众防骗识骗能力 → 第8条第一款要求成立。 | `art8_public_education_iff`, `art8_public_education_negated_iff`, `art8_public_education_edges` |
| 第8条第二款（精准宣传教育） | 教育行政等部门和村居委会 ∧ 结合受害群体分布特征 ∧ 加强老年人青少年宣传教育 ∧ 增强针对性精准性 ∧ 开展五进活动 → 第8条第二款要求成立。 | `art8_targeted_education_iff`, `art8_targeted_education_negated_iff`, `art8_targeted_education_edges` |
| 第8条第三款第一句（单位内部防范） | 各单位 ∧ 加强内部防范工作 ∧ 对工作人员开展防范教育 → 第8条第三款第一句要求成立。 | `art8_internal_prevention_iff`, `art8_internal_prevention_negated_iff`, `art8_internal_prevention_edges` |
| 第8条第三款第二句（个人防范意识） | 个人 ∧ 加强电信网络诈骗防范意识 → 第8条第三款第二句要求成立。 | `art8_individual_awareness_iff`, `art8_individual_awareness_negated_iff`, `art8_individual_awareness_edges` |
| 第8条第三款第三句（协助配合） | 单位、个人 ∧ 协助配合有关部门依照本法规定开展反电信网络诈骗工作 → 第8条第三款第三句要求成立。 | `art8_assistance_cooperation_iff`, `art8_assistance_cooperation_negated_iff`, `art8_assistance_cooperation_edges` |

**未纳入本模块。** “反电信网络诈骗宣传”“相关法律和知识”“防骗意识和识骗能力”“受害群体的分布等特征”“针对性、精准性”“内部防范”“防范意识”“协助、配合”的认定，均由外部规范或事实核定。

**适用说明。** 第8条五组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-public-education.json`](../../../data/semantic_coverage/anti-telecom-fraud-public-education.json)。
