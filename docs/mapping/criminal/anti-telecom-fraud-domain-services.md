## 《反电信网络诈骗法》第二十四条：域名解析、跳转、链接转换服务核验与日志留存追溯

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：提供域名解析、域名跳转、网址链接转换服务的，应当按照国家有关规定，核验域名注册、解析信息和互联网协议地址的真实性、准确性，规范域名跳转，记录并留存所提供相应服务的日志信息，支持实现对解析、跳转、转换记录的溯源。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.DomainServices`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条（域名服务核验与日志追溯） | 提供域名解析、跳转、链接转换服务 ∧ 按国家规定核验真实准确 ∧ 规范域名跳转 ∧ 记录留存日志信息 ∧ 支持溯源 → 第24条要求成立。 | `art24_domain_services_iff`, `art24_domain_services_negated_iff`, `art24_domain_services_edges` |

**未纳入本模块。** “域名解析、域名跳转、网址链接转换服务”“国家有关规定”“日志信息”“溯源”的认定，均由外部规范或事实核定。

**适用说明。** 第24条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-domain-services.json`](../../../data/semantic_coverage/anti-telecom-fraud-domain-services.json)。
