# Scientific and civilized training and athletes' physical and mental health: Sports Law Art. 43

[中文](../../../topics/administrative/sports-scientific-training.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ScientificTraining.lean) · [Mapping](../../mapping/administrative/sports-scientific-training.md)

Article 43 of the Sports Law provides: 国家加强体育训练科学技术研究、开发和应用，对运动员实行科学、文明的训练，维护运动员身心健康。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of science/technology research and application, scientific and civilized training, and physical and mental health.

## Boundaries proved by the model

- **Article 43**: strengthen sports training science/technology research, development and application ∧ implement scientific and civilized training for athletes ∧ safeguard athletes' physical and mental health.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Scientific and civilized training”**: standards and prohibited means.
2. **“Safeguard athletes' physical and mental health”**: subjects of the duty.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 43 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ScientificTraining` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScientificTraining.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
