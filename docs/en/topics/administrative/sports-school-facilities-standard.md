# School sports venue and facility standards and protection: Sports Law Art. 32

[中文](../../../topics/administrative/sports-school-facilities-standard.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SchoolSportsFacilitiesStandard.lean) · [Mapping](../../mapping/administrative/sports-school-facilities-standard.md)

Article 32 of the Sports Law provides: 学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新。学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of national standards, inspection/maintenance/update, venue guarantees and prohibited occupation.

## Boundaries proved by the model

- **Article 32**: configure venues/facilities/equipment per national standards ∧ regularly inspect, maintain and update ∧ venues must meet sports activity needs ∧ no arbitrary occupation or diversion to other uses.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Relevant state standards”**: names and versions of standards.
2. **“Arbitrary occupation or diversion”**: determination and liability.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 32 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
