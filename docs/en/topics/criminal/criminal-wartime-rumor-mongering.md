# Spreading rumors to mislead in wartime: elements and fixed-term bounds under Criminal Law Art. 378

[中文](../../../topics/criminal/criminal-wartime-rumor-mongering.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRumorMongeringCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-rumor-mongering.md)

Article 378 of the Criminal Law provides: spreading rumors in wartime to mislead people and disturbing military morale — up to three years, criminal detention or public surveillance; if the circumstances are serious: three to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 378; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “wartime”, “spreading rumors to mislead”, “disturbing military morale” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention and public surveillance.

## Boundaries proved by the model

- **Article 378 (elements)**: spreads rumors to mislead in wartime ∧ disturbs military morale → elements established.
- **Article 378 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 378 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to ten years = 36–120 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“Wartime”**: start, end and assessment (interaction with Article 451 “wartime as used in this chapter”).
2. **“Spreading rumors to mislead”**: forms of conduct and content requirements.
3. **“Disturbing military morale”**: the assessment standard.
4. **“Serious circumstances”**: the assessment standard.
5. **Boundary with wartime incitement offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 378 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRumorMongeringCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRumorMongeringCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
