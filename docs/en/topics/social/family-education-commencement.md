# Commencement date: Family Education Promotion Law Art. 55

[中文](../../../topics/social/family-education-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationCommencement.lean) · [Mapping](../../mapping/social/family-education-commencement.md)

Article 55 of the Family Education Promotion Law provides: 本法自2022年1月1日起施行。

## Sources and scope

- The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01).
- Distinct from the existing `FamilyEducation` modules; no duplication.
- Not covered: specific assessment of effect of the commencement date.

## Boundaries proved by the model

- **Article 55**: this Law takes effect on January 1, 2022.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **Transitional coordination**: coordination with other laws and norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 55 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationCommencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationCommencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
