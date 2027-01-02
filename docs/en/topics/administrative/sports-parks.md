# Sports park construction and free opening: Sports Law Art. 85

[中文](../../../topics/administrative/sports-parks.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsParks.lean) · [Mapping](../../mapping/administrative/sports-parks.md)

Article 85 of the Sports Law provides: 国家推进体育公园建设，鼓励地方因地制宜发展特色体育公园，推动体育公园免费开放，满足公民体育健身需求。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of sports park construction, characteristic development, free opening and fitness needs.

## Boundaries proved by the model

- **Article 85**: promote sports park construction ∧ encourage localities to develop characteristic sports parks based on local conditions ∧ promote free opening of sports parks ∧ meet citizens' sports fitness needs.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Characteristic sports parks”**: identification standards.
2. **“Free opening”**: scope of opening and supporting measures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 85 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsParks` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsParks.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
