# Scientific fitness concept: Sports Law Art. 17

[中文](../../../topics/administrative/sports-scientific-fitness-advocacy.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ScientificFitnessAdvocacy.lean) · [Mapping](../../mapping/administrative/sports-scientific-fitness-advocacy.md)

Article 17 of the Sports Law provides: 国家倡导公民树立和践行科学健身理念，主动学习健身知识，积极参加健身活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the scientific fitness concept, fitness knowledge, and fitness activities.

## Boundaries proved by the model

- **Article 17**: establish and practise scientific fitness concept ∧ proactively learn fitness knowledge ∧ actively participate in fitness activities.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **Normative effect of “advocates”**: whether it creates actionable obligations.
2. **“Scientific fitness concept”**: standards of judgment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 17 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
