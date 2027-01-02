# Limitation period for prosecution: statutory maximum punishment tiers under Criminal Law Art. 87

[中文](../../../topics/criminal/criminal-limitation-period.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LimitationPeriodCrime.lean) · [Mapping](../../mapping/criminal/criminal-limitation-period.md)

Article 87 of the Criminal Law provides: no prosecution after the following periods: (1) where the maximum statutory punishment is fixed-term imprisonment of less than five years, five years; (2) five years or more but less than ten years, ten years; (3) ten years or more, fifteen years; (4) life imprisonment or death, twenty years. If prosecution is deemed necessary after twenty years, it shall be submitted to the Supreme People's Procuratorate for approval.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 87; supporting source is Article 45 (term of fixed-term imprisonment).
- Distinct from the existing general-part modules; no duplication.
- Not covered: determining the “maximum statutory punishment”, computing the elapsed years, approval of prosecution, Article 88 extension and Article 89 commencement and interruption.

## Boundaries proved by the model

- **Article 87 items 1–3 (max statutory punishment is fixed-term)**: with max statutory term between 6 and 180 months: <60 → 5 years; 60–119 → 10 years; 120–180 → 15 years.
- **Article 87 item 4 (max statutory punishment is life imprisonment or death)**: limitation period is 20 years.

## Examples and boundaries

- 59 months → 5 years established, 10 years negated; 60 months → 10 years established; 119 months → 10 years established; 120 months → 15 years established; 180 months → 15 years established, 10 years negated; 5 months → negated (below the Article 45 six-month floor).
- Life imprisonment/death tier: 19 years negated, 20 years established, 21 years negated.

## Questions for legal review

1. **“Maximum statutory punishment”**: the upper limit of the statutory range and how it is determined.
2. **Elapsed years**: interaction with Article 89 commencement and interruption.
3. **“If prosecution is deemed necessary after twenty years, it shall be submitted to the Supreme People's Procuratorate for approval”**: the approval procedure (not modeled).
4. **Article 88 cases not subject to the limitation period**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 87 on given facts; element and fact determination and prosecutorial discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationPeriodCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationPeriodCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
