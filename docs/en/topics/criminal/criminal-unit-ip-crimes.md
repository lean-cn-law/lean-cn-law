# Unit crimes under this section (IP crimes): the two requirements under Criminal Law Art. 220

[中文](../../../topics/criminal/criminal-unit-ip-crimes.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnitIpCrimesCrime.lean) · [Mapping](../../mapping/criminal/criminal-unit-ip-crimes.md)

Article 220 of the Criminal Law provides: where a unit commits a crime provided in Articles 213 to 219-1 of this section, the unit shall be fined, and the directly responsible persons in charge and other directly responsible personnel shall be punished in accordance with the respective articles of this section.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 220.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “unit”, “crimes provided in Articles 213 to 219-1 of this section” and “directly responsible persons in charge and other directly responsible personnel”; the elements and penalties of the respective articles.

## Boundaries proved by the model

- **Article 220 (unit crimes under this section)**: unit ∧ commits a crime in Articles 213 to 219-1 of this section → unit fined and directly responsible personnel punished per respective articles.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Unit”**: scope.
2. **The listed articles (Articles 213 to 219-1)**: interaction with their own models and Article 220.
3. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 220 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitIpCrimesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitIpCrimesCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
