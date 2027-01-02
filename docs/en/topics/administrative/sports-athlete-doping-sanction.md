# Handling of athletes' anti-doping violations: Sports Law Art. 117

[中文](../../../topics/administrative/sports-athlete-doping-sanction.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AthleteDopingSanction.lean) · [Mapping](../../mapping/administrative/sports-athlete-doping-sanction.md)

Article 117 of the Sports Law provides: 运动员违规使用兴奋剂的，由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出取消参赛资格、取消比赛成绩或者禁赛等处理。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of anti-doping violations and handling measures.

## Boundaries proved by the model

- **Article 117**: athlete violates anti-doping rules ∧ handled by relevant sports social organizations, athlete management units or sports event organizers ∧ measures include disqualification, cancellation of competition results or suspension etc.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Etc. handling measures”**: scope of the catch-all measures.
2. **“Relevant sports social organizations”**: determination of the handling body.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 117 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
