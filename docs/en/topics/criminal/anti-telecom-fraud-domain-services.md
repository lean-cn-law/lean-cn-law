# Verification and log traceability for domain resolution, jump and link conversion services: Anti-Telecom Fraud Law Art. 24

[中文](../../../topics/criminal/anti-telecom-fraud-domain-services.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/DomainServices.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-domain-services.md)

Article 24 of the Anti-Telecom and Online Fraud Law provides: 提供域名解析、域名跳转、网址链接转换服务的，应当按照国家有关规定，核验域名注册、解析信息和互联网协议地址的真实性、准确性，规范域名跳转，记录并留存所提供相应服务的日志信息，支持实现对解析、跳转、转换记录的溯源。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of the listed domain services, “State regulations”, “log information” and “traceability”.

## Boundaries proved by the model

- **Article 24**: provides domain services ∧ verifies accuracy ∧ standardizes domain jumps ∧ records logs ∧ supports traceability.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“URL link conversion services”**: scope.
2. **“Log information”**: retention period and content.
3. **“Traceability”**: requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 24 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
