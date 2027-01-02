# Evading recovery of tax arrears: elements, amount tiers and fixed-term bounds under Criminal Law Art. 203

[中文](../../../topics/criminal/criminal-tax-arrears-evasion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TaxArrearsEvasionCrime.lean) · [Mapping](../../mapping/criminal/criminal-tax-arrears-evasion.md)

Article 203 of the Criminal Law provides: a taxpayer who, having failed to pay the tax payable, adopts the means of transferring or concealing property, causing the tax authority to be unable to recover the tax arrears, where the amount is 10,000 yuan or more but less than 100,000 yuan — up to three years or criminal detention, and/or a fine of 1 to 5 times the tax arrears; where the amount is 100,000 yuan or more: three to seven years and a fine of 1 to 5 times the tax arrears.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 203; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “transferring or concealing property”, “causing the tax authority unable to recover” and “amount”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 203 (elements)**: owes tax ∧ transfers or conceals property ∧ causes tax authority unable to recover → elements established.
- **Article 203 amount tiers**: basic tier 10,000 ≤ amount < 100,000 yuan; aggravated tier 100,000 ≤ amount yuan; the tiers are exclusive.
- **Article 203 fixed-term bounds**: basic tier 6–36 months; aggravated tier 36–84 months.
- **Article 203 fine multiple bounds**: tax arrears ≤ fine ∧ fine ≤ 5 × tax arrears (1 to 5 times, inclusive, in fen).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Amount bounds: 9,999 yuan negated (below 10,000); 10,000 and 99,999 yuan basic tier established; 100,000 yuan basic tier negated and aggravated tier established.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.
- Fine multiple: with tax arrears of 100,000 yuan (10,000,000 fen), 9,999,999 fen negated, 10,000,000 fen (1×) established, 50,000,000 fen (5×) established, 50,000,001 fen negated.

## Questions for legal review

1. **“Transferring or concealing property”**: forms of conduct.
2. **“Causing the tax authority unable to recover”**: causation and assessment standard.
3. **“Amount”**: whether it refers to the tax arrears and its interaction with Article 201.
4. **Boundary with Article 202 (resisting tax payment)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 203 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxArrearsEvasionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxArrearsEvasionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
