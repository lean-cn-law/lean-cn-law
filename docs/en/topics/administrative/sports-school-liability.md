# Liability of schools: Sports Law Art. 111

[中文](../../../topics/administrative/sports-school-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SchoolLiability.lean) · [Mapping](../../mapping/administrative/sports-school-liability.md)

Article 111 of the Sports Law provides: 学校违反本法有关规定的，由有关主管部门责令改正；对负有责任的领导人员和直接责任人员依法给予处分。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of school violations, correction orders and sanctions.

## Boundaries proved by the model

- **Article 111**: school violates relevant provisions of this Law ∧ competent department orders correction ∧ responsible leaders and directly responsible personnel sanctioned according to law.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Relevant provisions of this Law”**: scope of schools' obligations.
2. **“Competent department”**: determination of the competent authority.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 111 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SchoolLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolLiability.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
