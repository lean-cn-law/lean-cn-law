# Illegally using special eavesdropping or photo-taking equipment: elements and fixed-term bounds under Criminal Law Art. 284

[中文](../../../topics/criminal/criminal-eavesdropping-equipment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EavesdroppingEquipmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-eavesdropping-equipment.md)

Article 284 of the Criminal Law provides: illegally using special eavesdropping or photo-taking equipment, causing serious consequences — up to two years, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 284; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “special eavesdropping or photo-taking equipment”, “illegally uses” and “causes serious consequences”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 284 (elements)**: illegally uses special eavesdropping or photo-taking equipment ∧ causes serious consequences → elements established.
- **Article 284 fixed-term bounds**: up to two years is 6–24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here.

## Examples and boundaries

- Both elements established → elements established; either negated → negated; one element undetermined with the other established → undetermined.
- Month bounds: 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **“Special eavesdropping or photo-taking equipment”**: the scope of equipment (including the distinction from special espionage equipment).
2. **“Illegally uses”**: the boundary between lawful and unlawful use.
3. **“Causes serious consequences”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 284 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EavesdroppingEquipmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EavesdroppingEquipmentCrime.lean --check-downstream` generated 19 candidates (19 valid, 0 invalid), killed 19/19 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
