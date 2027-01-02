# Supporting sports development in designated regions: Sports Law Art. 7

[中文](../../../topics/administrative/sports-regional-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/RegionalSupport.lean) · [Mapping](../../mapping/administrative/sports-regional-support.md)

Article 7 of the Sports Law provides: 国家采取财政支持、帮助建设体育设施等措施，扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of measures and designated regions.

## Boundaries proved by the model

- **Article 7**: State adopts fiscal support, assistance in building sports facilities and other measures ∧ supports sports development in old revolutionary base areas, ethnic minority areas, border areas and economically underdeveloped areas.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“And other measures”**: scope of measures.
2. **“Economically underdeveloped areas”**: designating authority and standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.RegionalSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RegionalSupport.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
