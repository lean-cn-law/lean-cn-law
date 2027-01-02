# Real-name registration of telephone users and agent management: Anti-Telecom Fraud Law Art. 9

[中文](../../../topics/criminal/anti-telecom-fraud-real-name-registration.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/RealNameRegistration.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-real-name-registration.md)

Article 9 of the Anti-Telecom and Online Fraud Law provides: 电信业务经营者应当依法全面落实电话用户真实身份信息登记制度。基础电信企业和移动通信转售企业应当承担对代理商落实电话用户实名制管理责任，在协议中明确代理商实名制登记的责任和有关违约处置措施。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “telecom business operator”, “real identity registration system”, “basic telecom and mobile resale enterprises”, “agents” and “breach measures”.

## Boundaries proved by the model

- **Article 9 para. 1**: telecom operator ∧ comprehensive real-name registration.
- **Article 9 para. 2**: basic/resale enterprise ∧ agent real-name management responsibility ∧ responsibility and breach measures in agreement.

## Examples and boundaries

- Two-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Real identity registration system”**: content.
2. **“Agents”**: scope.
3. **“Breach measures”**: form.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 9 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
