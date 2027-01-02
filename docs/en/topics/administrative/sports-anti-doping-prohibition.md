# Anti-doping prohibitions in sports: Sports Law Art. 53

[中文](../../../topics/administrative/sports-anti-doping-prohibition.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AntiDopingProhibition.lean) · [Mapping](../../mapping/administrative/sports-anti-doping-prohibition.md)

Article 53 of the Sports Law provides: 国家提倡健康文明、公平竞争的体育运动，禁止在体育运动中使用兴奋剂。任何组织和个人不得组织、强迫、欺骗、教唆、引诱体育运动参加者在体育运动中使用兴奋剂，不得向体育运动参加者提供或者变相提供兴奋剂。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of doping and prohibited conduct.

## Boundaries proved by the model

- **Article 53**: advocate healthy, civilized, fair-competition sports ∧ no doping use ∧ no organizing/coercing/deceiving/instigating/inducing doping use ∧ no providing or disguisedly providing doping.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Doping”**: prohibited list and determining bodies.
2. **“Disguisedly providing”**: circumstances and standard of proof.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 53 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
