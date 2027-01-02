# Kindergarten sports activities: Sports Law Art. 34

[中文](../../../topics/administrative/sports-kindergarten-activities.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/KindergartenSportsActivities.lean) · [Mapping](../../mapping/administrative/sports-kindergarten-activities.md)

Article 34 of the Sports Law provides: 幼儿园应当为学前儿童提供适宜的室内外活动场地和体育设施、器材，开展符合学前儿童特点的体育活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of suitability and whether activities suit preschool characteristics.

## Boundaries proved by the model

- **Article 34**: kindergartens provide suitable indoor and outdoor activity venues and sports facilities/equipment ∧ carry out sports activities suited to preschool children's characteristics.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Suitable indoor and outdoor activity venues”**: standards.
2. **“Suited to preschool children's characteristics”**: activity design judgment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 34 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
