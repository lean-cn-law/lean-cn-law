# Preferential treatment for outstanding athletes in employment and further education: Sports Law Art. 46

[中文](../../../topics/administrative/sports-outstanding-athlete-treatment.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/OutstandingAthletePreferentialTreatment.lean) · [Mapping](../../mapping/administrative/sports-outstanding-athlete-treatment.md)

Article 46 of the Sports Law provides: 国家对优秀运动员在就业和升学方面给予优待。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of outstanding athletes, employment/further education, and preferential treatment.

## Boundaries proved by the model

- **Article 46**: State gives preferential treatment to outstanding athletes in employment ∧ gives preferential treatment in further education.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Outstanding athletes”**: determining body and standards.
2. **“Employment and further education”**: forms and procedures of preferential treatment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 46 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
