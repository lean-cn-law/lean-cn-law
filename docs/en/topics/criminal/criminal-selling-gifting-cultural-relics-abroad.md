# Illegally selling or giving precious cultural relics to foreigners: elements and fixed-term bounds under Criminal Law Art. 325

[中文](../../../topics/criminal/criminal-selling-gifting-cultural-relics-abroad.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingCulturalRelicsAbroadCrime.lean) · [Mapping](../../mapping/criminal/criminal-selling-gifting-cultural-relics-abroad.md)

Article 325 of the Criminal Law has two paragraphs: paragraph 1 — violating cultural relics protection regulations, privately selling or privately giving to foreigners collected precious cultural relics that the state prohibits from export: up to five years or criminal detention, and may also be fined. Paragraph 2 — where a unit commits the crime of the preceding paragraph: a fine on the unit and punishment of the directly responsible persons in charge and other directly responsible persons according to the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 325; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “cultural relics protection regulations”, “collected precious cultural relics prohibited from export”, “privately sells”, “privately gives”, “foreigners”, “unit” and “directly responsible persons in charge and other directly responsible persons”, and the amount of fines; surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 325 para. 1 (elements)**: violates cultural relics protection regulations ∧ (privately sells ∨ privately gives to foreigners collected precious cultural relics prohibited from export) → elements established.
- **Article 325 para. 1 fixed-term bounds**: up to five years = 6–60 months (criminal detention and “may also be fined” not modeled).
- **Article 325 para. 2 (unit crime)**: unit ∧ commits the crime of para. 1 → fine on the unit and punishment of the directly responsible persons in charge and other directly responsible persons according to para. 1.

## Examples and boundaries

- Conjunction plus alternative: not violating cultural relics protection regulations → negated; violation with either act established → established; both acts negated → negated; violation undetermined with one act established → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.
- Unit crime: unit and para. 1 crime both established → established; not a unit or no para. 1 crime → negated; an undetermined element → undetermined.

## Questions for legal review

1. **“Cultural relics protection regulations”**: scope (statutes, administrative regulations, departmental rules, etc.).
2. **“Collected precious cultural relics prohibited from export”**: scope and grading of cultural relics.
3. **“Privately sells” and “privately gives”**: whether indirect transactions or forms other than gratuitous delivery are included.
4. **“Foreigners”**: the definition of foreign natural persons and foreign entities.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 325 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingCulturalRelicsAbroadCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingCulturalRelicsAbroadCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
