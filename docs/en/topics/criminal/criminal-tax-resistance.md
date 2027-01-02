# Resisting tax payment: elements, fixed-term and fine multiple bounds under Criminal Law Art. 202

[中文](../../../topics/criminal/criminal-tax-resistance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TaxResistanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-tax-resistance.md)

Article 202 of the Criminal Law provides: refusing to pay tax by violence or threats — up to three years or criminal detention, and a fine of 1 to 5 times the unpaid tax; if the circumstances are serious: three to seven years and a fine of 1 to 5 times the unpaid tax.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 202; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violence or threats”, “refusing to pay tax” and “serious circumstances”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 202 (elements)**: violence or threats ∧ refuses to pay tax → elements established.
- **Article 202 (two penalty tiers)**: elements established and circumstances not serious → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 202 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.
- **Article 202 fine multiple bounds**: unpaid tax ≤ fine ∧ fine ≤ 5 × unpaid tax (1 to 5 times, inclusive, in fen).

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.
- Fine multiple: with unpaid tax of 100,000 yuan (10,000,000 fen), 9,999,999 fen negated, 10,000,000 fen (1×) established, 50,000,000 fen (5×) established, 50,000,001 fen negated.

## Questions for legal review

1. **“Violence or threats”**: scope and degree.
2. **“Refusing to pay tax”**: the assessment standard.
3. **“Serious circumstances”**: the assessment standard.
4. **Boundary with Article 203 (evading recovery of tax arrears)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 202 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxResistanceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxResistanceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
