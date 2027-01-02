# Military defection: elements and fixed-term bounds under Criminal Law Art. 430

[中文](../../../topics/criminal/criminal-military-defection.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDefectionCrime.lean) · [Mapping](../../mapping/criminal/criminal-military-defection.md)

Article 430 of the Criminal Law has two paragraphs: paragraph 1 — during the performance of official duties, leaving one's post without authorization, defecting abroad or defecting while outside the country, harming state military interests: up to five years or criminal detention; if the circumstances are serious: five years or more. Paragraph 2 — defecting by piloting aircraft or warships, or other especially serious circumstances: ten years or more, life imprisonment or death.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 430; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “during official duties”, “leaving post without authorization”, “defecting abroad”, “defecting while outside the country”, “harms state military interests”, “serious circumstances”, “defecting by piloting aircraft or warships” and “other especially serious circumstances”; criminal detention, life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 430 para. 1 (elements)**: leaves post during official duties ∧ (defects abroad ∨ defects outside the country) ∧ harms state military interests → elements established.
- **Article 430 para. 1 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 430 para. 1 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.
- **Article 430 para. 2 (elements)**: defects by piloting aircraft or warships ∨ has other especially serious circumstances.
- **Article 430 para. 2 fixed-term bounds**: ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Para. 1 conjunction plus alternative: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Para. 2 alternative: either circumstance established → established; both negated → negated; one undetermined with the other negated → undetermined.
- Exclusivity (para. 1): when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“During official duties” and “leaving post without authorization”**: the assessment standard.
2. **“Defecting abroad” and “defecting while outside the country”**: forms of conduct and boundary.
3. **“Harms state military interests”**: the assessment standard.
4. **“Serious circumstances” and “other especially serious circumstances”**: the assessment standard.
5. **Application of life imprisonment and death**: not modeled; left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 430 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDefectionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDefectionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
