# Illegally selling or privately giving cultural relic collections: elements and fixed-term bounds under Criminal Law Art. 327

[中文](../../../topics/criminal/criminal-selling-gifting-protected-relic-collections.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingProtectedRelicCollectionsCrime.lean) · [Mapping](../../mapping/criminal/criminal-selling-gifting-protected-relic-collections.md)

Article 327 of the Criminal Law provides: violating cultural relics protection regulations, where state-owned museums, libraries or other units sell or privately give state-protected cultural relic collections to non-state-owned units or individuals — a fine on the unit, and up to three years or criminal detention for the directly responsible persons in charge and other directly responsible persons.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 327; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “cultural relics protection regulations”, “state-owned museums, libraries or other units”, “state-protected cultural relic collections”, “non-state-owned units or individuals” and “directly responsible persons in charge and other directly responsible persons”, and the amount of fines; surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 327 (elements)**: violates cultural relics protection regulations ∧ is a state-owned museum, library or other unit ∧ (sells ∨ privately gives to non-state-owned units or individuals state-protected cultural relic collections) → elements established.
- **Article 327 fixed-term bounds**: up to three years = 6–36 months (criminal detention and the fine on the unit not modeled).

## Examples and boundaries

- Conjunction plus alternative: violation, unit subject and delivery act (sale or private gift) all present → established; any negated → negated; with an undetermined element → undetermined (e.g. both sale and private gift negated with the rest established → negated).
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“State-owned museums, libraries or other units”**: scope of subjects (whether state-owned enterprises/institutions or other state bodies are included).
2. **“State-protected cultural relic collections”**: scope and grading.
3. **“Non-state-owned units or individuals”**: scope and assessment.
4. **Fine on the unit and punishment of directly responsible persons**: the specific application of dual punishment under this article.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 327 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingProtectedRelicCollectionsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingProtectedRelicCollectionsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
