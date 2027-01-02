# Validity of nationality acquired or lost before promulgation: Nationality Law Art. 17

[中文](../../../topics/constitutional/nationality-transitional-validity.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityTransitionalValidity.lean) · [Mapping](../../mapping/constitutional/nationality-transitional-validity.md)

Article 17 of the Nationality Law provides: 本法公布前，已经取得中国国籍的或已经丧失中国国籍的，继续有效。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of pre-promulgation acquisition/loss and continuing validity.

## Boundaries proved by the model

- **Article 17**: PRC nationality acquired or lost before promulgation ∧ continues to be valid.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Before promulgation”**: basis for determining historical acquisition or loss.
2. **“Continues to be valid”**: coordination with Article 9 automatic loss.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 17 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
