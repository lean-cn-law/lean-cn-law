# Taking client funds off the books: elements, fixed-term and fine bounds under Criminal Law Art. 187

[中文](../../../topics/criminal/criminal-off-book-client-funds.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OffBookClientFundsCrime.lean) · [Mapping](../../mapping/criminal/criminal-off-book-client-funds.md)

Article 187 of the Criminal Law provides: bank or other financial institution staff who take client funds off the books, where the amount is huge or major losses are caused — up to five years or criminal detention, and a fine of 20,000 yuan or more but 200,000 yuan or less; where the amount is especially huge or especially major losses are caused: five years or more and a fine of 50,000 yuan or more but 500,000 yuan or less.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 187; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “staff of a bank or other financial institution”, “taking client funds off the books”, “huge amount, major losses” and “especially huge, especially major losses”; criminal detention; para. 2 unit crime; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 187 para. 1 (elements)**: staff of a bank or other financial institution ∧ takes client funds off the books ∧ (huge amount or major losses) → elements established.
- **Article 187 para. 1 (two penalty tiers)**: elements established and not especially serious → basic tier; elements established and especially serious → aggravated tier; the tiers are exclusive.
- **Article 187 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.
- **Article 187 fine bounds**: basic tier 2,000,000–20,000,000 fen (20,000 to 200,000 yuan); aggravated tier 5,000,000–50,000,000 fen (50,000 to 500,000 yuan).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.
- Fine bounds: basic tier 1,999,999 fen negated, 2,000,000 fen established, 20,000,000 fen established, 20,000,001 fen negated; aggravated tier 4,999,999 fen negated, 5,000,000 fen established, 50,000,000 fen established, 50,000,001 fen negated.

## Questions for legal review

1. **“Taking client funds off the books”**: forms of conduct.
2. **“Huge amount” and “major losses”**: the assessment standard.
3. **“Especially huge amount” and “especially major losses”**: the assessment standard.
4. **Para. 2 unit crime**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 187 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OffBookClientFundsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OffBookClientFundsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
