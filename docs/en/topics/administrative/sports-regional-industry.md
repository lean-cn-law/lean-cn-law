# Regional sports industry coordination and characteristic development: Sports Law Art. 73

[中文](../../../topics/administrative/sports-regional-industry.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/RegionalSportsIndustry.lean) · [Mapping](../../mapping/administrative/sports-regional-industry.md)

Article 73 of the Sports Law provides: 国家建立健全区域体育产业协调互动机制，推动区域间体育产业资源交流共享，促进区域体育协调发展。国家支持地方发挥资源优势，发展具有区域特色、民族特色的体育产业。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of coordination mechanisms, resource sharing, regional coordination and characteristic industries.

## Boundaries proved by the model

- **Article 73**: establish regional sports industry coordination and interaction mechanism ∧ promote resource exchange and sharing ∧ promote coordinated regional sports development ∧ support localities to leverage resource advantages ∧ develop sports industries with regional and ethnic characteristics.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Regional and ethnic characteristics”**: identification standards and support methods.
2. **“Coordination and interaction mechanism”**: levels and participating subjects.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 73 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
