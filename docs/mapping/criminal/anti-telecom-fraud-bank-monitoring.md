## 《反电信网络诈骗法》第十八条：异常账户和可疑交易监测、跨机构统一监测系统与信息使用限制

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。中国人民银行统筹建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，会同国务院公安部门完善与电信网络诈骗犯罪资金流转特点相适应的反洗钱可疑交易报告制度。对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.BankMonitoring`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第一款（监测机制） | 银行业金融机构、非银行支付机构 ∧ 加强账户及支付结算监测 ∧ 建立完善异常账户和可疑交易监测机制 → 第18条第一款要求成立。 | `art18_monitoring_system_iff`, `art18_monitoring_system_negated_iff`, `art18_monitoring_system_edges` |
| 第18条第二款（跨机构统一监测系统） | 中国人民银行统筹 ∧ 建立跨机构反洗钱统一监测系统 ∧ 会同国务院公安部门完善可疑交易报告制度 → 第18条第二款要求成立。 | `art18_unified_system_iff`, `art18_unified_system_negated_iff`, `art18_unified_system_edges` |
| 第18条第三款（风险防范措施） | 银行/非银行支付机构 ∧ 监测识别异常账户和可疑交易 ∧ 根据风险采取必要防范措施 → 第18条第三款要求成立。 | `art18_preventive_measures_iff`, `art18_preventive_measures_negated_iff`, `art18_preventive_measures_edges` |
| 第18条第四款（信息收集用途限制） | 银行/非银行支付机构 ∧ 依第一款收集必要交易信息和设备位置信息 ∧ 未经客户授权不得用于反电信网络诈骗以外用途 → 第18条第四款限制要求成立。 | `art18_information_use_iff`, `art18_information_use_negated_iff`, `art18_information_use_edges` |

**未纳入本模块。** “异常账户和可疑交易监测机制”“跨机构反洗钱统一监测系统”“可疑交易报告制度”“必要的防范措施”“必要的交易信息、设备位置信息”“客户授权”的认定，均由外部规范或事实核定。

**适用说明。** 第18条四款均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json`](../../../data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json)。
