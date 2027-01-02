## 《反电信网络诈骗法》第十四条：非法设备、软件的禁止与识别阻断报告

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：任何单位和个人不得非法制造、买卖、提供或者使用下列设备、软件：（一）电话卡批量插入设备；（二）具有改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能的设备、软件；（三）批量账号、网络地址自动切换系统，批量接收提供短信验证、语音验证的平台；（四）其他用于实施电信网络诈骗等违法犯罪的设备、软件。电信业务经营者、互联网服务提供者应当采取技术措施，及时识别、阻断前款规定的非法设备、软件接入网络，并向公安机关和相关行业主管部门报告。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.IllegalDevices`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条第一款（禁止行为） | 任何单位和个人 ∧ 非法制造、买卖、提供或者使用 ∧ 属于所列设备、软件之一 → 第14条第一款禁止要求成立。 | `art14_prohibited_conduct_iff`, `art14_prohibited_conduct_negated_iff`, `art14_prohibited_conduct_edges` |
| 第14条第一款（一）至（四）范围 | （一）至（四）任一成立 → 属于前款所列设备、软件。 | `art14_device_categories_iff`, `art14_device_categories_negated_iff`, `art14_device_categories_edges` |
| 第14条第二款（识别阻断报告） | 电信业务经营者、互联网服务提供者 ∧ 采取技术措施识别、阻断接入网络 ∧ 向公安机关和相关行业主管部门报告 → 第14条第二款要求成立。 | `art14_provider_blocking_and_reporting_iff`, `art14_provider_blocking_and_reporting_negated_iff`, `art14_provider_blocking_and_reporting_edges` |

**未纳入本模块。** “电话卡批量插入设备”“改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能”“批量账号、网络地址自动切换系统”“短信验证、语音验证的平台”的认定，均由外部规范或事实核定。

**适用说明。** 第14条第一款禁止行为、第二款识别阻断报告为合取结构，四类设备软件范围为择一。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-illegal-devices.json`](../../../data/semantic_coverage/anti-telecom-fraud-illegal-devices.json)。
