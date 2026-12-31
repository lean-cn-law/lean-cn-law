# National Family Education Promotion Week: Family Education Promotion Law Art. 13

[中文](../../../topics/social/family-education-week.md) · [Lean model](../../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationWeek.lean) · [Mapping](../../mapping/social/family-education-week.md)

Article 13 of the Family Education Promotion Law provides: 每年5月15日国际家庭日所在周为全国家庭教育宣传周。

## Sources and scope

- The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01).
- Distinct from the existing `FamilyEducation` modules; no duplication.
- Not covered: exact date calculation of the week containing that day and promotion week activities.

## Boundaries proved by the model

- **Article 13**: International Family Day is a valid Gregorian date and is May 15 ∧ the week containing it is the National Family Education Promotion Week.

## Examples and boundaries

- Date check: `⟨2026,5,15⟩` established; `⟨2026,5,14⟩` negated.

## Questions for legal review

1. **“Week containing”**: week start/end calculation rule (Monday–Sunday, etc.).
2. **“Promotion week”**: organizing body and content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
