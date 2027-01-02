# Departmental supervision and inspection and lawful standardized conduct: Anti-Telecom Fraud Law Art. 28

[中文](../../../topics/criminal/anti-telecom-fraud-supervision-inspection.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/SupervisionInspection.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-supervision-inspection.md)

Article 28 of the Anti-Telecom and Online Fraud Law provides: 金融、电信、网信部门依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查。有关监督检查活动应当依法规范开展。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “finance/telecom/cyberspace departments”, “according to duties”, “compliance with this Law” and “according to law and standards”.

## Boundaries proved by the model

- **Article 28 sentence 1**: finance/telecom/cyberspace departments ∧ supervise institutions and operators on compliance according to duties.
- **Article 28 sentence 2**: supervision inspection activities ∧ conducted according to law and standards.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“According to duties”**: division among departments.
2. **“Compliance with this Law”**: inspection content.
3. **“According to law and standards”**: procedural requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 28 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
