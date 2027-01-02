# Warning and dissuasion system, recovery/return and victim assistance: Anti-Telecom Fraud Law Art. 34

[中文](../../../topics/criminal/anti-telecom-fraud-victim-assistance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/VictimAssistance.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-victim-assistance.md)

Article 34 of the Anti-Telecom and Online Fraud Law provides: 公安机关应当会同金融、电信、网信部门组织银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者等建立预警劝阻系统，对预警发现的潜在被害人，根据情况及时采取相应劝阻措施。对电信网络诈骗案件应当加强追赃挽损，完善涉案资金处置制度，及时返还被害人的合法财产。对遭受重大生活困难的被害人，符合国家有关救助条件的，有关方面依照规定给予救助。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of warning/dissuasion system, recovery, major living difficulty and assistance conditions.

## Boundaries proved by the model

- **Article 34 sentence 1**: public security with departments ∧ establishes warning/dissuasion system ∧ timely dissuasion.
- **Article 34 sentence 2**: strengthens recovery ∧ improves funds disposal system ∧ timely return of lawful property.
- **Article 34 sentence 3**: major living difficulty ∧ meets assistance conditions ∧ assistance granted according to rules.

## Examples and boundaries

- Three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Potential victims”**: assessment.
2. **“Funds disposal system”**: content.
3. **“State assistance conditions”**: basis.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 34 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
