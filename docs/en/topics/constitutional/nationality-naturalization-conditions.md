# Conditions for foreigners to join PRC nationality: Nationality Law Art. 7

[中文](../../../topics/constitutional/nationality-naturalization-conditions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityNaturalizationConditions.lean) · [Mapping](../../mapping/constitutional/nationality-naturalization-conditions.md)

Article 7 of the Nationality Law provides: 外国人或无国籍人，愿意遵守中国宪法和法律，并具有下列条件之一的，可以经申请批准加入中国国籍：一、中国人的近亲属；二、定居在中国的；三、有其它正当理由。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of foreigner status, willingness, conditions and approval.

## Boundaries proved by the model

- **Article 7**: foreigner or stateless person ∧ willing to comply with the Constitution and laws of China ∧ one of the three conditions ∧ application approved.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Other legitimate reasons”**: scope of the catch-all.
2. **“Close relatives”**: basis for defining the scope of relatives.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
