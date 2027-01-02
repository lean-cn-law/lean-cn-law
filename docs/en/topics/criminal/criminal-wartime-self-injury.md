# Self-inflicted injury in wartime: elements and fixed-term bounds under Criminal Law Art. 434

[中文](../../../topics/criminal/criminal-wartime-self-injury.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeSelfInjuryCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-self-injury.md)

Article 434 of the Criminal Law provides: in wartime, injuring oneself to evade military duties — up to three years; if the circumstances are serious: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 434; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “wartime”, “injuring oneself”, “evading military duties” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 434 (elements)**: in wartime ∧ injures oneself ∧ evades military duties → elements established.
- **Article 434 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 434 fixed-term bounds**: basic tier up to three years = 6–36 months (no criminal detention); aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Wartime”**: interaction with Article 451 “wartime as used in this chapter”.
2. **“Injuring oneself”**: forms of conduct and degree.
3. **“Evading military duties”**: the assessment standard.
4. **“Serious circumstances”**: the assessment standard.
5. **Boundary with deserting from battle and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 434 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeSelfInjuryCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeSelfInjuryCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
