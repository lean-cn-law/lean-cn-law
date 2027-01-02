# Vocational training, social security, employment and entrepreneurship services for retired athletes: Sports Law Art. 47

[中文](../../../topics/administrative/sports-retired-athlete-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/RetiredAthleteSupport.lean) · [Mapping](../../mapping/administrative/sports-retired-athlete-support.md)

Article 47 of the Sports Law provides: 各级人民政府加强对退役运动员的职业技能培训和社会保障，为退役运动员就业、创业提供指导和服务。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of vocational training, social security, employment and entrepreneurship guidance.

## Boundaries proved by the model

- **Article 47**: governments at all levels strengthen vocational skills training and social security ∧ provide guidance and services for employment and entrepreneurship of retired athletes.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Retired athletes”**: identification and retirement procedure.
2. **“Social security”**: linkage and supplementary payment of insurance.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 47 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
