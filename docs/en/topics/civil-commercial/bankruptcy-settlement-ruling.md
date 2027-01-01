# Settlement ruling, announcement and exercise of secured rights: Enterprise Bankruptcy Law Art. 96

[中文](../../../topics/civil-commercial/bankruptcy-settlement-ruling.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/SettlementRulingAndSecuredRights.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-settlement-ruling.md)

Article 96 of the Enterprise Bankruptcy Law provides: 人民法院经审查认为和解申请符合本法规定的，应当裁定和解，予以公告，并召集债权人会议讨论和解协议草案。对债务人的特定财产享有担保权的权利人，自人民法院裁定和解之日起可以行使权利。

## Sources and scope

- The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01).
- Distinct from the existing `Bankruptcy` modules; no duplication.
- Not covered: specific assessment of application conformity, ruling, announcement, meeting convening, secured-right holders and timing of exercise.

## Boundaries proved by the model

- **Article 96(1)**: settlement application conforms to Law ∧ rules settlement ∧ public announcement ∧ convenes creditors' meeting to discuss settlement agreement draft.
- **Article 96(2)**: holder of security right over specific property of debtor ∧ may exercise rights from the date of the court's settlement ruling.

## Examples and boundaries

- Two paragraphs modelled separately, each a conjunction.

## Questions for legal review

1. **“Conforms to this Law”**: standards for reviewing settlement applications.
2. **“May exercise rights”**: resumption and limits of secured rights.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 96 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
