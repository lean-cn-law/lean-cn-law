# Anti-doping agency: Sports Law Art. 57

[中文](../../../topics/administrative/sports-anti-doping-agency.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AntiDopingAgency.lean) · [Mapping](../../mapping/administrative/sports-anti-doping-agency.md)

Article 57 of the Sports Law provides: 国家设立反兴奋剂机构。反兴奋剂机构及其检查人员依照法定程序开展检查，有关单位和人员应当予以配合，任何单位和个人不得干涉。反兴奋剂机构依法公开反兴奋剂信息，并接受社会监督。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of inspection procedures, cooperation, interference and information disclosure/supervision.

## Boundaries proved by the model

- **Article 57**: establish anti-doping agency ∧ conduct inspections per legal procedure ∧ cooperation from units/persons ∧ no interference ∧ disclose anti-doping information per law ∧ accept public supervision.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Legal procedures”**: sampling/testing procedures and due process.
2. **“Shall not interfere”**: determination and remedies for interference.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 57 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingAgency` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingAgency.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
