# Commencement date: Law of Lawyers Art. 65

[中文](../../../topics/administrative/lawyer-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/LawyerCommencement.lean) · [Mapping](../../mapping/administrative/lawyer-commencement.md)

Article 65 of the Law of Lawyers provides: 本法自2008年6月1日起施行。

## Sources and scope

- The Law of Lawyers of the PRC (`cn_04_027`, fourth amendment 2026-08-28, effective 2026-09-01).
- Distinct from the existing `LawyersAndNotarization` modules; no duplication.
- Not covered: specific assessment of effect of the commencement date.

## Boundaries proved by the model

- **Article 65**: this Law takes effect on June 1, 2008.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **Transitional coordination**: coordination with other laws and norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 65 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
