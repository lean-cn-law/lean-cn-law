# Guidance and regulation of youth sports training services: Sports Law Art. 37

[中文](../../../topics/administrative/sports-youth-training-regulation.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/YouthSportsTrainingRegulation.lean) · [Mapping](../../mapping/administrative/sports-youth-training-regulation.md)

Article 37 of the Sports Law provides: 体育行政部门会同有关部门引导和规范企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of guidance/regulation and sports training services.

## Boundaries proved by the model

- **Article 37**: sports administrative department, together with relevant departments, guides and regulates ∧ enterprises, public institutions, social organizations and sports professionals provide sports training and other services to youth.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Guide and regulate”**: administrative guidance and regulatory methods.
2. **“Sports training and other services”**: scope and qualification requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 37 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
