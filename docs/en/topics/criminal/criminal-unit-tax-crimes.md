# Unit crimes under this section: the two requirements under Criminal Law Art. 211

[中文](../../../topics/criminal/criminal-unit-tax-crimes.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnitTaxCrimesCrime.lean) · [Mapping](../../mapping/criminal/criminal-unit-tax-crimes.md)

Article 211 of the Criminal Law provides: where a unit commits a crime provided in Article 201, 203, 204, 207, 208 or 209 of this section, the unit shall be fined, and the directly responsible persons in charge and other directly responsible personnel shall be punished in accordance with the respective articles.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 211.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “unit”, “crimes under Articles 201, 203, 204, 207, 208, 209 of this section” and “directly responsible persons in charge and other directly responsible personnel”; the elements and penalties of the respective articles.

## Boundaries proved by the model

- **Article 211 (unit crimes under this section)**: unit ∧ commits one of the crimes in Articles 201, 203, 204, 207, 208, 209 → unit fined and directly responsible personnel punished per respective articles.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Unit”**: scope.
2. **The listed articles (201, 203, 204, 207, 208, 209)**: interaction with their own models and Article 211.
3. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 211 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitTaxCrimesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitTaxCrimesCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
