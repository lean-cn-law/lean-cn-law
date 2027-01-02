# Liability of state organs and their staff: Sports Law Art. 109

[中文](../../../topics/administrative/sports-state-organ-staff-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/StateOrganStaffLiability.lean) · [Mapping](../../mapping/administrative/sports-state-organ-staff-liability.md)

Article 109 of the Sports Law provides: 国家机关及其工作人员违反本法规定，有下列行为之一的，由其所在单位、主管部门或者上级机关责令改正；对负有责任的领导人员和直接责任人员依法给予处分：（一）对违法行为不依法查处的；（二）侵占、挪用、截留、克扣、私分体育资金的；（三）在组织体育赛事活动时，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；（四）其他不依法履行职责的行为。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the four listed behaviors and types of sanctions.

## Boundaries proved by the model

- **Article 109**: state organs and staff violate this Law ∧ any of the listed behaviors ∧ ordered to correct by unit, competent department or superior organ ∧ responsible leaders and directly responsible personnel sanctioned according to law.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Other failures to perform duties according to law”**: scope of the catch-all provision.
2. **“Sanction”**: types and legal basis of sanctions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 109 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
