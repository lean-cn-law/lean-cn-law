# Care and safeguards for special groups' participation in national fitness activities: Sports Law Art. 23

[中文](../../../topics/administrative/sports-special-groups-fitness-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SpecialGroupsFitnessSupport.lean) · [Mapping](../../mapping/administrative/sports-special-groups-fitness-support.md)

Article 23 of the Sports Law provides: 全社会应当关心和支持未成年人、妇女、老年人、残疾人参加全民健身活动。各级人民政府应当采取措施，为未成年人、妇女、老年人、残疾人安全参加全民健身活动提供便利和保障。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of care, support, measures, convenience and safeguards.

## Boundaries proved by the model

- **Article 23**: the whole society cares for and supports participation of minors, women, the elderly and persons with disabilities ∧ governments at all levels take measures ∧ provide convenience and safeguards for safe participation.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Safe participation”**: safety standards and convenience measures.
2. **“The whole society”**: identification of obligated subjects.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 23 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
