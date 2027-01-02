# National fitness plan and coordination mechanism: Sports Law Art. 18

[中文](../../../topics/administrative/sports-national-fitness-plan.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/NationalFitnessPlan.lean) · [Mapping](../../mapping/administrative/sports-national-fitness-plan.md)

Article 18 of the Sports Law provides: 国家推行全民健身计划，制定和实施体育锻炼标准，定期开展公民体质监测和全民健身活动状况调查，开展科学健身指导工作。国家建立全民健身工作协调机制。县级以上人民政府应当定期组织有关部门对全民健身计划实施情况进行评估，并将评估情况向社会公开。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of exercise standards, physique monitoring, evaluation and disclosure.

## Boundaries proved by the model

- **Article 18**: implement national fitness plan ∧ formulate and implement exercise standards ∧ regularly conduct physique monitoring and fitness survey ∧ carry out scientific fitness guidance ∧ establish coordination mechanism ∧ county-level-or-above government regularly organizes evaluation ∧ disclose evaluation to the public.

## Examples and boundaries

- Seven-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Physical exercise standards”**: formulating bodies and types of standards.
2. **“Make public”**: scope and time limit of disclosure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 18 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
