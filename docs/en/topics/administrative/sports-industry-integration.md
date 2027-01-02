# Support, regulation and integrated development of the sports industry: Sports Law Art. 70

[中文](../../../topics/administrative/sports-industry-integration.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryIntegration.lean) · [Mapping](../../mapping/administrative/sports-industry-integration.md)

Article 70 of the Sports Law provides: 国家支持和规范发展体育用品制造、体育服务等体育产业，促进体育与健康、文化、旅游、养老、科技等融合发展。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of sports goods manufacturing and services industries and integrated sectors.

## Boundaries proved by the model

- **Article 70**: support and regulate development of sports goods manufacturing, sports services and other sports industries ∧ promote integrated development of sports with health, culture, tourism, elderly care, science and technology.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sports services”**: scope of service sectors.
2. **“Integrated development”**: industrial policies and regulatory boundaries of integration.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 70 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
