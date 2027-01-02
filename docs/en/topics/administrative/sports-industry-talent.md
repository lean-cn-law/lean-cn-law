# Professional talent cultivation for the sports industry: Sports Law Art. 75

[中文](../../../topics/administrative/sports-industry-talent.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryTalent.lean) · [Mapping](../../mapping/administrative/sports-industry-talent.md)

Article 75 of the Sports Law provides: 国家鼓励有条件的高等学校设置体育产业相关专业，开展校企合作，加强职业教育和培训，培养体育产业专业人才，形成有效支撑体育产业发展的人才队伍。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of major establishment, university-enterprise cooperation, vocational training, talent cultivation and talent team.

## Boundaries proved by the model

- **Article 75**: encourage qualified universities to offer sports industry majors ∧ carry out university-enterprise cooperation ∧ strengthen vocational education and training ∧ cultivate sports industry professionals ∧ form a talent team supporting sports industry development.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Qualified higher education institutions”**: conditions and approval.
2. **“Talent team effectively supporting sports industry development”**: evaluation indicators.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 75 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
