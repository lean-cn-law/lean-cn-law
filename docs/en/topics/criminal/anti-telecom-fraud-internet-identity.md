# Real identity requirements for internet services and prohibition of service without identity: Anti-Telecom Fraud Law Art. 21

[中文](../../../topics/criminal/anti-telecom-fraud-internet-identity.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/InternetIdentity.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-internet-identity.md)

Article 21 of the Anti-Telecom and Online Fraud Law provides: 电信业务经营者、互联网服务提供者为用户提供下列服务，在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息，用户不提供真实身份信息的，不得提供服务：（一）提供互联网接入服务；（二）提供网络代理等网络地址转换服务；（三）提供互联网域名注册、服务器托管、空间租用、云服务、内容分发服务；（四）提供信息、软件发布服务，或者提供即时通讯、网络交易、网络游戏、网络直播发布、广告推广服务。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of the four service categories.

## Boundaries proved by the model

- **Article 21 para. 1**: telecom/internet provider ∧ provides listed services ∧ requires real identity info when signing/confirming.
- **Article 21 para. 1 sentence 2**: user does not provide real identity info ∧ no service provided.
- **Article 21 categories (1)–(4)**: disjunction of four categories.

## Examples and boundaries

- Requirement and prohibition are conjunctions; service categories are a disjunction.

## Questions for legal review

1. **“Network proxy/address translation services”**: scope.
2. **“Information/software publishing services”**: scope.
3. **“Real identity information”**: content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 21 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
