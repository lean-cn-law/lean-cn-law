# Surrender: elements and fixed-term bounds under Criminal Law Art. 423

[中文](../../../topics/criminal/criminal-surrender.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderCrime.lean) · [Mapping](../../mapping/criminal/criminal-surrender.md)

Article 423 of the Criminal Law provides: paragraph 1 — fearing death on the battlefield and voluntarily laying down arms to surrender to the enemy: three to ten years; if the circumstances are serious: ten years or more, or life imprisonment. Paragraph 2 — serving the enemy after surrender: ten years or more, life imprisonment or death.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 423; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “battlefield”, “fearing death”, “voluntarily laying down arms to surrender to the enemy”, “serious circumstances” and “serving the enemy”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 423 para. 1 (elements)**: fears death on the battlefield ∧ voluntarily lays down arms to surrender to the enemy → elements established.
- **Article 423 para. 1 (two penalty tiers)**: elements established and circumstances not serious → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 423 para. 1 fixed-term bounds**: basic tier three to ten years = 36–120 months; aggravated tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment not modeled).
- **Article 423 para. 2 (elements)**: surrenders ∧ serves the enemy after surrender → elements established.
- **Article 423 para. 2 fixed-term bounds**: ten years or more = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Fearing death”**: assessment as an element.
2. **“Voluntarily laying down arms to surrender to the enemy”**: forms of conduct and when complete.
3. **“Serious circumstances”**: the assessment standard.
4. **“Serving the enemy”**: scope.
5. **Application of life imprisonment and death**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 423 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
