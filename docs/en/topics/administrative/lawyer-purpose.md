# Legislative purpose: Law of Lawyers Art. 1

[中文](../../../topics/administrative/lawyer-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/LawyerPurpose.lean) · [Mapping](../../mapping/administrative/lawyer-purpose.md)

Article 1 of the Law of Lawyers provides: 为了完善律师制度，规范律师执业行为，保障律师依法执业，发挥律师在社会主义法治建设中的作用，根据宪法，制定本法。

## Sources and scope

- The Law of Lawyers of the PRC (`cn_04_027`, fourth amendment 2026-08-28, effective 2026-09-01).
- Distinct from the existing `LawyersAndNotarization` modules; no duplication.
- Not covered: specific assessment of the five purposes.

## Boundaries proved by the model

- **Article 1**: improve lawyer system ∧ regulate lawyers' practice conduct ∧ safeguard lawful practice ∧ give play to lawyers' role in socialist rule of law ∧ in accordance with the Constitution.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Give play to lawyers' role in socialist rule of law”**: concrete content.
2. **“In accordance with the Constitution”**: boundaries of constitutional interpretation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose.lean --check-downstream` generated 17 candidates (17 valid, 0 invalid), killed 17/17 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
