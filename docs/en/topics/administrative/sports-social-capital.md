# Social capital investment in the sports industry: Sports Law Art. 74

[中文](../../../topics/administrative/sports-social-capital.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SocialCapitalInSports.lean) · [Mapping](../../mapping/administrative/sports-social-capital.md)

Article 74 of the Sports Law provides: 国家鼓励社会资本投入体育产业，建设体育设施，开发体育产品，提供体育服务。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of social capital investment, facility construction, product development and service provision.

## Boundaries proved by the model

- **Article 74**: State encourages social capital investment in sports industry ∧ build sports facilities ∧ develop sports products ∧ provide sports services.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Social capital”**: scope of subjects and access methods.
2. **“Sports products” and “sports services”**: identification standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 74 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
