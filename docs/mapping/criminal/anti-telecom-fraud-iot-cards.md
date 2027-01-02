## 《反电信网络诈骗法》第十二条：物联网卡风险评估、登记、转售信息传送与监测处置

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：电信业务经营者建立物联网卡用户风险评估制度，评估未通过的，不得向其销售物联网卡；严格登记物联网卡用户身份信息；采取有效技术措施限定物联网卡开通功能、使用场景和适用设备。单位用户从电信业务经营者购买物联网卡再将载有物联网卡的设备销售给其他用户的，应当核验和登记用户身份信息，并将销量、存量及用户实名信息传送给号码归属的电信业务经营者。电信业务经营者对物联网卡的使用建立监测预警机制。对存在异常使用情形的，应当采取暂停服务、重新核验身份和使用场景或者其他合同约定的处置措施。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.IoTCards`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条第一款（风险评估与登记控制） | 电信业务经营者 ∧ 建立风险评估制度 ∧ 评估未通过不得销售 ∧ 严格登记身份信息 ∧ 采取技术措施限定功能场景设备 → 第12条第一款要求成立。 | `art12_iot_risk_assessment_iff`, `art12_iot_risk_assessment_negated_iff`, `art12_iot_risk_assessment_edges` |
| 第12条第二款（单位用户转售） | 单位用户 ∧ 购买物联网卡再销售载有物联网卡的设备 ∧ 核验登记身份信息 ∧ 传送销量存量实名信息给号码归属经营者 → 第12条第二款要求成立。 | `art12_iot_resale_iff`, `art12_iot_resale_negated_iff`, `art12_iot_resale_edges` |
| 第12条第三款（监测预警与异常处置） | 电信业务经营者 ∧ 建立监测预警机制 ∧ 存在异常使用情形 ∧ 采取暂停服务、重新核验或者其他合同约定措施 → 第12条第三款要求成立。 | `art12_iot_monitoring_iff`, `art12_iot_monitoring_negated_iff`, `art12_iot_monitoring_edges` |

**未纳入本模块。** “风险评估制度”“评估未通过”“有效技术措施”“异常使用情形”“合同约定的处置措施”的认定，均由外部规范或事实核定。

**适用说明。** 第12条三款分别为五、四、四要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-iot-cards.json`](../../../data/semantic_coverage/anti-telecom-fraud-iot-cards.json)。
