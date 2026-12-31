## 《反电信网络诈骗法》第三十四条：预警劝阻系统、追赃挽损返还与被害人救助

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：公安机关应当会同金融、电信、网信部门组织银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者等建立预警劝阻系统，对预警发现的潜在被害人，根据情况及时采取相应劝阻措施。对电信网络诈骗案件应当加强追赃挽损，完善涉案资金处置制度，及时返还被害人的合法财产。对遭受重大生活困难的被害人，符合国家有关救助条件的，有关方面依照规定给予救助。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.VictimAssistance`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第34条第一句（预警劝阻） | 公安机关会同金融、电信、网信部门 ∧ 组织相关机构、经营者等建立预警劝阻系统 ∧ 对潜在被害人及时劝阻 → 第34条第一句要求成立。 | `art34_warning_dissuasion_iff`, `art34_warning_dissuasion_negated_iff`, `art34_warning_dissuasion_edges` |
| 第34条第二句（追赃挽损返还） | 加强追赃挽损 ∧ 完善涉案资金处置制度 ∧ 及时返还合法财产 → 第34条第二句要求成立。 | `art34_recovery_and_return_iff`, `art34_recovery_and_return_negated_iff`, `art34_recovery_and_return_edges` |
| 第34条第三句（被害人救助） | 遭受重大生活困难 ∧ 符合国家有关救助条件 ∧ 有关方面依规救助 → 第34条第三句要求成立。 | `art34_victim_assistance_iff`, `art34_victim_assistance_negated_iff`, `art34_victim_assistance_edges` |

**未纳入本模块。** “预警劝阻系统”“潜在被害人”“追赃挽损”“涉案资金处置制度”“重大生活困难”“国家有关救助条件”的认定，均由外部规范或事实核定。

**适用说明。** 第34条三句均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第034条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-victim-assistance.json`](../../../data/semantic_coverage/anti-telecom-fraud-victim-assistance.json)。
