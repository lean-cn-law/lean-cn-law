## 《反电信网络诈骗法》第十三条：主叫号码传送、线路出租与国际通信出入口规范

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：电信业务经营者应当规范真实主叫号码传送和电信线路出租，对改号电话进行封堵拦截和溯源核查。电信业务经营者应当严格规范国际通信业务出入口局主叫号码传送，真实、准确向用户提示来电号码所属国家或者地区，对网内和网间虚假主叫、不规范主叫进行识别、拦截。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.CallerId`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条第一款（主叫与线路规范） | 电信业务经营者 ∧ 规范真实主叫号码传送和电信线路出租 ∧ 对改号电话进行封堵拦截和溯源核查 → 第13条第一款要求成立。 | `art13_caller_id_and_line_rules_iff`, `art13_caller_id_and_line_rules_negated_iff`, `art13_caller_id_and_line_rules_edges` |
| 第13条第二款（国际出入口规范） | 电信业务经营者 ∧ 严格规范国际通信业务出入口局主叫号码传送 ∧ 真实、准确提示来电号码所属国家或者地区 ∧ 对网内和网间虚假主叫、不规范主叫识别、拦截 → 第13条第二款要求成立。 | `art13_international_gateway_iff`, `art13_international_gateway_negated_iff`, `art13_international_gateway_edges` |

**未纳入本模块。** “真实主叫号码传送”“电信线路出租”“改号电话”“国际通信业务出入口局”“虚假主叫、不规范主叫”的认定，均由外部规范或事实核定。

**适用说明。** 第13条第一款为三要件合取，第二款为四要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-caller-id.json`](../../../data/semantic_coverage/anti-telecom-fraud-caller-id.json)。
