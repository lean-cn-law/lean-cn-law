# Fraudulently obtaining exit documents: elements and fixed-term bounds under Criminal Law Art. 319

[中文](../../../topics/criminal/criminal-fraudulent-exit-documents.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentExitDocumentsCrime.lean) · [Mapping](../../mapping/criminal/criminal-fraudulent-exit-documents.md)

Article 319 of the Criminal Law has two paragraphs: paragraph 1 — under the pretext of labour export, economic and trade exchanges or other pretexts, engaging in fraud to obtain passports, visas or other exit documents for use in organizing others to cross the border illegally: up to three years and a fine; if the circumstances are serious: three to ten years and a fine. Paragraph 2 — where a unit commits the crime of the preceding paragraph: a fine on the unit and punishment of the directly responsible persons in charge and other directly responsible persons according to the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 319; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “labour export, trade or other pretext”, “deception”, “exit documents”, “for use in organizing others to cross the border illegally”, “serious circumstances”, “unit” and “directly responsible persons in charge and other directly responsible persons”, and the amount of fines; surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 319 para. 1 (elements)**: under labour export, trade or other pretext ∧ engages in deception ∧ fraudulently obtains passports, visas or other exit documents ∧ for use in organizing others to cross the border illegally → elements established.
- **Article 319 para. 1 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 319 para. 1 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to ten years = 36–120 months (no criminal detention or public surveillance here; fines not modeled).
- **Article 319 para. 2 (unit crime)**: unit ∧ commits the crime of para. 1 → fine on the unit and punishment of the directly responsible persons in charge and other directly responsible persons according to para. 1.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.
- Unit crime: unit and para. 1 crime both established → established; not a unit or no para. 1 crime → negated; an undetermined element → undetermined.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.

## Questions for legal review

1. **“Labour export, trade or other pretext”**: scope and assessment.
2. **“For use in organizing others to cross the border illegally”**: whether actual use in an organizing act is required.
3. **“Serious circumstances”**: the assessment standard.
4. **“Directly responsible persons in charge and other directly responsible persons”** in unit crime: scope and assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 319 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentExitDocumentsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentExitDocumentsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
