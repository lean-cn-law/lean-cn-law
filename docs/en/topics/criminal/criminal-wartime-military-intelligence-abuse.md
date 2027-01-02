# Concealing or falsely reporting military intelligence; refusing or falsely transmitting military orders: elements and fixed-term bounds under Criminal Law Art. 422

[中文](../../../topics/criminal/criminal-wartime-military-intelligence-abuse.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeMilitaryIntelligenceAbuseCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-military-intelligence-abuse.md)

Article 422 of the Criminal Law provides: intentionally concealing or falsely reporting military intelligence, or refusing to transmit or falsely transmitting military orders, to the detriment of military operations — three to ten years; causing major losses to battle or campaign: ten years or more, life imprisonment or death.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 422; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “intentionally concealing”, “falsely reporting military intelligence”, “refusing or falsely transmitting military orders”, “harms military operations” and “major losses”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 422 (elements)**: (conceals or falsely reports military intelligence ∨ refuses or falsely transmits military orders) ∧ harms military operations → elements established.
- **Article 422 (two penalty tiers)**: elements established and no major losses → basic tier; elements established and major losses to battle or campaign → aggravated tier; the tiers are exclusive.
- **Article 422 fixed-term bounds**: basic tier three to ten years = 36–120 months; aggravated tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Alternative plus conjunction: where harm to military operations holds, either act established → established; harm negated or both acts negated → negated; where harm holds, one act undetermined and the other established → established, one act undetermined and the other negated → undetermined.
- Exclusivity: when elements are established and major losses are undetermined, both tiers are undetermined.
- Month bounds: in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Military intelligence” and “military orders”**: scope and form.
2. **“Intentionally concealing or falsely reporting” and “refusing or falsely transmitting”**: forms of conduct.
3. **“Harms military operations”**: the assessment standard.
4. **“Major losses to battle or campaign”**: the assessment standard.
5. **Application of life imprisonment and death**: not modeled; left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 422 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeMilitaryIntelligenceAbuseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeMilitaryIntelligenceAbuseCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
