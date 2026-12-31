# Malpractice in failing to levy or under-levying tax: elements and fixed-term bounds under Criminal Law Art. 404

[中文](../../../topics/criminal/criminal-tax-underlevy-malpractice.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TaxUnderlevyMalpracticeCrime.lean) · [Mapping](../../mapping/criminal/criminal-tax-underlevy-malpractice.md)

Article 404 of the Criminal Law provides: tax authority personnel who engage in favouritism and malpractice by failing to levy or levying less than the tax due, causing major losses to state tax revenue — up to five years or criminal detention; causing especially major losses: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 404; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “tax authority personnel”, “favouritism and malpractice”, “tax due”, “major losses” and “especially major losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 404 (elements)**: tax authority personnel engage in favouritism and malpractice ∧ (fail to levy ∨ levy less than the tax due) ∧ cause major losses to state tax revenue → elements established.
- **Article 404 (two penalty tiers)**: elements established and no especially major losses → basic tier; elements established and especially major losses → aggravated tier; the tiers are exclusive.
- **Article 404 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Conjunction plus alternative: tax personnel in favouritism and malpractice with (non-levy or under-levy) and major losses → established; any element negated → negated; an undetermined element → undetermined (e.g. both non-levy and under-levy negated with the rest established → negated).
- Exclusivity: when elements are established and especially major losses are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Tax authority personnel”**: scope.
2. **“Favouritism and malpractice”**: forms of conduct.
3. **“Tax due”**: calculation and assessment.
4. **“Major losses” and “especially major losses”**: the amount thresholds.
5. **Concurrence with abuse of power and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 404 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxUnderlevyMalpracticeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxUnderlevyMalpracticeCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
