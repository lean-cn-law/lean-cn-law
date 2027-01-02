# Principles of sports work: Sports Law Art. 2

[中文](../../../topics/administrative/sports-work-principles.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/Principles.lean) · [Mapping](../../mapping/administrative/sports-work-principles.md)

Article 2 of the Sports Law provides: 体育工作坚持中国共产党的领导，坚持以人民为中心，以全民健身为基础，普及与提高相结合，推动体育事业均衡、充分发展，推进体育强国和健康中国建设。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of each principle.

## Boundaries proved by the model

- **Article 2**: uphold CPC leadership ∧ people-centered ∧ national fitness as foundation ∧ combine popularization and improvement ∧ balanced and full development ∧ leading sports nation and healthy China.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Combining popularization with improvement”**: characterization of the two kinds of activity.
2. **“Balanced and full development”**: standards of measurement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.Principles` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Principles.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
