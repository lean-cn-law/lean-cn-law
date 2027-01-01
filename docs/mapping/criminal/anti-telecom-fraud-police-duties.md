## 《反电信网络诈骗法》第二十七条：公安机关打击治理机制、队伍配合与立案侦查

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：公安机关应当建立完善打击治理电信网络诈骗工作机制，加强专门队伍和专业技术建设，各警种、各地公安机关应当密切配合，依法有效惩处电信网络诈骗活动。公安机关接到电信网络诈骗活动的报案或者发现电信网络诈骗活动，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.PoliceDuties`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第27条第一款（机制与队伍） | 公安机关 ∧ 建立完善工作机制 ∧ 加强专门队伍和专业技术建设 ∧ 各警种各地公安机关密切配合 ∧ 依法有效惩处 → 第27条第一款要求成立。 | `art27_mechanism_and_team_iff`, `art27_mechanism_and_team_negated_iff`, `art27_mechanism_and_team_edges` |
| 第27条第二款（立案侦查） | 接到报案或者发现电信网络诈骗活动 ∧ 依照《刑事诉讼法》规定立案侦查 → 第27条第二款要求成立。 | `art27_filing_and_investigation_iff`, `art27_filing_and_investigation_negated_iff`, `art27_filing_and_investigation_edges` |

**未纳入本模块。** “专门队伍和专业技术建设”“各警种、各地公安机关”“刑事诉讼法规定的立案侦查”的认定，均由外部规范或事实核定。

**适用说明。** 第27条第一款为五要件合取，第二款为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第027条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-police-duties.json`](../../../data/semantic_coverage/anti-telecom-fraud-police-duties.json)。
