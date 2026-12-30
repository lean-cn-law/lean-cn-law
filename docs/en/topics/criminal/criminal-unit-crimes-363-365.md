# Punishment of unit crimes in this section: Criminal Law Art. 366 applied to Articles 363, 364 and 365

[中文](../../../topics/criminal/criminal-unit-crimes-363-365.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrimesSection363To365.lean) · [Mapping](../../mapping/criminal/criminal-unit-crimes-363-365.md)

Article 366 of the Criminal Law provides: where a unit commits a crime provided for in Articles 363, 364 or 365 of this section, a fine is imposed on the unit, and the directly responsible persons in charge and other directly responsible persons are punished according to the respective article.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 366; supporting sources are Articles 363, 364 and 365 (defining the scope of “crimes provided for in this section”).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the elements and penalties of Articles 363, 364 and 365 themselves; the assessment of “unit” and “directly responsible persons in charge and other directly responsible persons” and the amount of fines.

## Boundaries proved by the model

- **Article 366 as to Article 363**: unit ∧ commits a crime provided for in Article 363 → fine on the unit, and the directly responsible persons are punished according to Article 363.
- **Article 366 as to Article 364**: unit ∧ commits a crime provided for in Article 364 → same, punished according to Article 364.
- **Article 366 as to Article 365**: unit ∧ commits a crime provided for in Article 365 → same, punished according to Article 365.

## Examples and boundaries

- Unit and the crime both established → established; not a unit or no crime under that article → negated; an undetermined element → undetermined.
- The three models correspond to the three offences and do not substitute for each other: the Article 363 unit penalty applies only to a crime provided for in Article 363, and likewise for the others.

## Questions for legal review

1. **“Crimes provided for in this section”**: the full scope of the offences under Articles 363–365 (including the second paragraphs on providing book numbers and organizing screenings).
2. **“According to the respective article”**: whether the directly responsible persons are subject to the respective article's penalty tiers.
3. **Boundary between unit crime and individual crime**: acting in the name of and for the benefit of a unit.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 366 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrimesSection363To365` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrimesSection363To365.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
