# Releasing prisoners of war: the two penalty tiers and fixed-term bounds under Criminal Law Art. 447

[中文](../../../topics/criminal/criminal-releasing-pow.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ReleasingPowCrime.lean) · [Mapping](../../mapping/criminal/criminal-releasing-pow.md)

Article 447 of the Criminal Law provides: releasing prisoners of war — up to five years; releasing important prisoners of war, multiple prisoners of war or in other serious circumstances — five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 447; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “releasing POWs”, “important prisoners of war”, “multiple prisoners of war” and “other serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 447 (two penalty tiers)**: releases POWs without important/multiple/serious circumstances → basic tier; releases POWs and important/multiple/serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 447 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more = 60–180 months (Article 45 fifteen-year ceiling).

## Examples and boundaries

- Exclusivity: when releasing POWs is established and the aggravating circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Releasing prisoners of war”**: forms of conduct.
2. **“Important prisoners of war” and “multiple prisoners of war”**: assessment standards.
3. **“Other serious circumstances”**: the assessment standard.
4. **Ceiling of the aggravated tier**: determined under Article 45's fifteen-year general maximum; whether any special provision applies is left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 447 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReleasingPowCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReleasingPowCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
