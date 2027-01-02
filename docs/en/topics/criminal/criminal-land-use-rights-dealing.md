# Illegally transferring or reselling land-use rights: elements, penalty tiers and fine ratio under Criminal Law Art. 228

[中文](../../../topics/criminal/criminal-land-use-rights-dealing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LandUseRightsDealingCrime.lean) · [Mapping](../../mapping/criminal/criminal-land-use-rights-dealing.md)

Article 228 of the Criminal Law provides: for profit, violating land administration laws, illegally transferring or reselling land-use rights, in serious circumstances — up to three years or criminal detention, and/or a fine of 5% to 20% of the price; in especially serious circumstances: three to seven years and a fine of 5% to 20% of the price.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 228; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “for profit”, “violating land management laws”, “illegally transferring or reselling land-use rights”, “serious circumstances” and “especially serious circumstances”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 228 (elements)**: for profit ∧ violates land management laws ∧ illegally transfers or resells land-use rights → elements established.
- **Article 228 (two penalty tiers)**: elements established and serious (not especially serious) → basic tier; elements established and especially serious → aggravated tier; the tiers are exclusive.
- **Article 228 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.
- **Article 228 fine ratio bounds**: 5 × price ≤ 100 × fine ∧ 100 × fine ≤ 20 × price (5% to 20% of price, inclusive, in fen).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious, the basic tier is negated; when serious circumstances are undetermined and not especially serious, the basic tier is undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.
- Fine ratio: with price of 100,000 yuan (10,000,000 fen), 499,999 fen negated, 500,000 fen (5%) established, 2,000,000 fen (20%) established, 2,000,001 fen negated.

## Questions for legal review

1. **“For profit”**: assessment.
2. **“Violating land management laws”**: scope.
3. **“Serious” and “especially serious circumstances”**: amount and circumstance standards.
4. **Boundary with administrative violations of land administration**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 228 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LandUseRightsDealingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LandUseRightsDealingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
