## 《反电信网络诈骗法》第二十六条：证据调取技术支持协助、涉诈线索移送与反馈机制

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：公安机关办理电信网络诈骗案件依法调取证据的，互联网服务提供者应当及时提供技术支持和协助。互联网服务提供者依照本法规定对有关涉诈信息、活动进行监测时，发现涉诈违法犯罪线索、风险信息的，应当依照国家有关规定，根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。有关部门应当建立完善反馈机制，将相关情况及时告知移送单位。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.ClueTransfer`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条第一款（证据调取协助） | 公安机关办理电信网络诈骗案件依法调取证据 ∧ 互联网服务提供者及时提供技术支持和协助 → 第26条第一款要求成立。 | `art26_evidence_assistance_iff`, `art26_evidence_assistance_negated_iff`, `art26_evidence_assistance_edges` |
| 第26条第二款第一句（线索移送） | 互联网服务提供者依法监测涉诈信息活动 ∧ 发现涉诈违法犯罪线索、风险信息 ∧ 依照国家有关规定按风险类型程度移送公安、金融、电信、网信等部门 → 第26条第二款第一句要求成立。 | `art26_clue_transfer_iff`, `art26_clue_transfer_negated_iff`, `art26_clue_transfer_edges` |
| 第26条第二款第二句（反馈机制） | 有关部门 ∧ 建立完善反馈机制 ∧ 将相关情况及时告知移送单位 → 第26条第二款第二句要求成立。 | `art26_feedback_mechanism_iff`, `art26_feedback_mechanism_negated_iff`, `art26_feedback_mechanism_edges` |

**未纳入本模块。** “依法调取证据”“技术支持和协助”“涉诈违法犯罪线索、风险信息”“涉诈风险类型、程度情况”的认定，均由外部规范或事实核定。

**适用说明。** 第26条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-clue-transfer.json`](../../../data/semantic_coverage/anti-telecom-fraud-clue-transfer.json)。
