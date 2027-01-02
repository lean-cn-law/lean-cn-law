# Non-recognition of dual nationality: Nationality Law Art. 3

[中文](../../../topics/constitutional/nationality-no-dual-nationality.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityNoDualNationality.lean) · [Mapping](../../mapping/constitutional/nationality-no-dual-nationality.md)

Article 3 of the Nationality Law provides: 中华人民共和国不承认中国公民具有双重国籍。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of Chinese citizen status and dual nationality.

## Boundaries proved by the model

- **Article 3**: Chinese citizen ∧ the PRC does not recognize dual nationality of Chinese citizens.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Does not recognize”**: determination and handling of dual nationality status.
2. **“Chinese citizen”**: situations involving Hong Kong and Macao residents.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 3 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
