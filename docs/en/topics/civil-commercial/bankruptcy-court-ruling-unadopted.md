# Court ruling on matters not adopted by the creditors' meeting: Enterprise Bankruptcy Law Art. 65

[中文](../../../topics/civil-commercial/bankruptcy-court-ruling-unadopted.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/CourtRulingOnUnadoptedMatters.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-court-ruling-unadopted.md)

Article 65 of the Enterprise Bankruptcy Law provides: 本法第六十一条第一款第八项、第九项所列事项，经债权人会议表决未通过的，由人民法院裁定。本法第六十一条第一款第十项所列事项，经债权人会议二次表决仍未通过的，由人民法院裁定。对前两款规定的裁定，人民法院可以在债权人会议上宣布或者另行通知债权人。

## Sources and scope

- The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01).
- Distinct from the existing `Bankruptcy` modules; no duplication.
- Not covered: specific assessment of relevant matters, failed votes, court rulings and announcement/notification methods.

## Boundaries proved by the model

- **Article 65(1)**: Article 61(1) items 8 and 9 failed vote ∧ court rules.
- **Article 65(2)**: Article 61(1) item 10 failed second vote ∧ court rules.
- **Article 65(3)**: rulings under preceding paragraphs ∧ court announces at meeting or separately notifies creditors.

## Examples and boundaries

- Three paragraphs modelled separately, each a two-way conjunction.

## Questions for legal review

1. **“Article 61(1) matters”**: scope of items 8, 9 and 10.
2. **“Separate notification”**: methods and time limits.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 65 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
