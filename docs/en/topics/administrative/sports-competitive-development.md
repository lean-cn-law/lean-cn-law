# Competitive sports development: Sports Law Art. 39

[中文](../../../topics/administrative/sports-competitive-development.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/CompetitiveSportsDevelopment.lean) · [Mapping](../../mapping/administrative/sports-competitive-development.md)

Article 39 of the Sports Law provides: 国家促进竞技体育发展，鼓励运动员提高竞技水平，在体育赛事中创造优异成绩，为国家和人民争取荣誉。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of competitive sports development, improving competitive level, excellent results and winning honor.

## Boundaries proved by the model

- **Article 39**: State promotes competitive sports development ∧ encourages athletes to improve competitive level ∧ achieve excellent results in sports events ∧ win honor for the country and the people.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Excellent results”**: evaluating subject and standards.
2. **“Win honor for the country and the people”**: method of determination.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 39 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.CompetitiveSportsDevelopment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.CompetitiveSportsDevelopment.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
