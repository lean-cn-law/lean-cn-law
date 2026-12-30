# Illegally producing or selling police equipment: elements, fixed-term bounds and unit crime under Criminal Law Art. 281

[中文](../../../topics/criminal/criminal-police-equipment-production-sale.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PoliceEquipmentProductionSaleCrime.lean) · [Mapping](../../mapping/criminal/criminal-police-equipment-production-sale.md)

Article 281 of the Criminal Law provides: illegally producing or selling uniforms of the people's police, vehicle license plates and other special marks or police equipment, under serious circumstances — up to three years, criminal detention or public surveillance, and/or a fine. Where a unit commits the offence of the preceding paragraph, the unit is fined and its directly responsible persons in charge and other directly responsible persons are punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 281; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “people's police uniforms, vehicle license plates and other special marks or police equipment”, “illegally produces or sells”, “serious circumstances”, “unit”, “directly responsible persons in charge and other directly responsible persons”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 281(1) (elements)**: illegally produces or sells people's police uniforms, vehicle license plates and other special marks or police equipment ∧ serious circumstances → elements established; fixed-term 6–36 months.
- **Article 281(2) (unit crime)**: unit ∧ commits the paragraph 1 offence → the unit is fined and the directly responsible persons are punished under paragraph 1.

## Examples and boundaries

- Illegally producing/selling police equipment + serious circumstances → elements established; either negated → negated; one element undetermined with the other established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Paragraph 2: unit + commits paragraph 1 offence → established; either negated → negated.

## Questions for legal review

1. **Objects**: the scope of “people's police uniforms, vehicle license plates and other special marks or police equipment”.
2. **“Illegally produces or sells” and “serious circumstances”**: assessment standards (including judicial interpretations).
3. **Paragraph 2**: unit crime and identifying directly responsible persons; fine amounts.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 281 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PoliceEquipmentProductionSaleCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PoliceEquipmentProductionSaleCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
