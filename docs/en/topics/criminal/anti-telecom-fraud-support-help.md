# Prohibition of support/help for telecom fraud and operators' monitoring duties: Anti-Telecom Fraud Law Art. 25

[中文](../../../topics/criminal/anti-telecom-fraud-support-help.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/SupportHelp.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-support-help.md)

Article 25 of the Anti-Telecom and Online Fraud Law provides: 任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助：（一）出售、提供个人信息；（二）帮助他人通过虚拟货币交易等方式洗钱；（三）其他为电信网络诈骗活动提供支持或者帮助的行为。电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置：（一）提供互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务；（二）提供信息发布或者搜索、广告推广、引流推广等网络推广服务；（三）提供应用程序、网站等网络技术、产品的制作、维护服务；（四）提供支付结算服务。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of support/help and business categories.

## Boundaries proved by the model

- **Article 25 para. 1**: any unit/individual ∧ provides support/help ∧ within listed categories.
- **Article 25 para. 1 (1)–(3)**: disjunction of three categories.
- **Article 25 para. 2**: telecom/internet provider ∧ reasonable duty of care ∧ monitors/identifies/disposes support activities ∧ listed business.
- **Article 25 para. 2 (1)–(4)**: disjunction of four business categories.

## Examples and boundaries

- Prohibition and duty are conjunctions; categories are disjunctions.

## Questions for legal review

1. **“Money laundering through virtual currency transactions, etc.”**: scope.
2. **“Reasonable duty of care”**: standards.
3. **“Network technology/product production and maintenance services”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 25 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
