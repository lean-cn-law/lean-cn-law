## 《反电信网络诈骗法》第十条：电话卡数量限制、异常办卡核查与核验机制

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：办理电话卡不得超出国家有关规定限制的数量。对经识别存在异常办卡情形的，电信业务经营者有权加强核查或者拒绝办卡。具体识别办法由国务院电信主管部门制定。国务院电信主管部门组织建立电话用户开卡数量核验机制和风险信息共享机制，并为用户查询名下电话卡信息提供便捷渠道。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.PhoneCardLimits`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条第一款（数量限制） | 未超出国家有关规定限制的数量 → 符合第10条第一款；超出的不符合。 | `art10_quantity_limit_iff`, `art10_quantity_limit_negated_iff`, `art10_quantity_limit_edges` |
| 第10条第二款（异常办卡） | 电信业务经营者 ∧ 经识别存在异常办卡情形 ∧ 加强核查或者拒绝办卡 → 第10条第二款权限成立。 | `art10_abnormal_card_handling_iff`, `art10_abnormal_card_handling_negated_iff`, `art10_abnormal_card_handling_edges` |
| 第10条第三款（机制建设） | 国务院电信主管部门 ∧ 组织建立开卡数量核验机制和风险信息共享机制 ∧ 为用户查询名下电话卡信息提供便捷渠道 → 第10条第三款要求成立。 | `art10_mechanisms_iff`, `art10_mechanisms_negated_iff`, `art10_mechanisms_edges` |

**未纳入本模块。** “国家有关规定限制的数量”“异常办卡情形”“具体识别办法”“开卡数量核验机制和风险信息共享机制”的认定，均由外部规范或事实核定。

**适用说明。** 第10条第一款为否定要件模型，第二、三款为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-phone-card-limits.json`](../../../data/semantic_coverage/anti-telecom-fraud-phone-card-limits.json)。
