# Forging or unauthorizedly manufacturing invoices, or selling forged or unauthorizedly manufactured invoices: Criminal Law Art. 209

[中文](../../../topics/criminal/criminal-forged-invoices.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForgedInvoicesCrime.lean) · [Mapping](../../mapping/criminal/criminal-forged-invoices.md)

Article 209 of the Criminal Law provides: forging, unauthorizedly manufacturing or selling forged or unauthorizedly manufactured other invoices that can be used to defraud export tax refunds or deduct tax — up to three years, criminal detention or public surveillance, and a fine of 20,000–200,000 yuan; where the quantity is huge: three to seven years and a fine of 50,000–500,000 yuan; where the quantity is especially huge: seven years or more and a fine of 50,000–500,000 yuan or confiscation of property. Forging, unauthorizedly manufacturing or selling forged or unauthorizedly manufactured other invoices other than those in the preceding paragraph — up to two years, criminal detention or public surveillance, and/or a fine of 10,000–50,000 yuan; in serious circumstances: two to seven years and a fine of 50,000–500,000 yuan.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 209; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “forging, unauthorizedly manufacturing”, “other invoices usable for export tax refund or tax deduction”, “other invoices outside the preceding paragraph”, “huge quantity”, “especially huge quantity” and “serious circumstances”; criminal detention, public surveillance and confiscation of property; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1**: elements (disjunction) ∧ special-invoice requirement; three penalty tiers (basic, huge, especially huge; exclusive); fixed-term bounds 6–36, 36–84, 84–180 months; basic fine 20,000–200,000 yuan, huge fine 50,000–500,000 yuan.
- **Paragraph 2**: elements (disjunction) ∧ ordinary-invoice requirement; two penalty tiers (basic, serious; exclusive); fixed-term bounds 6–24, 24–84 months; basic fine 10,000–50,000 yuan, serious fine 50,000–500,000 yuan.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84; 83/84/180/181 for 84–180; 5/6/24/25 for 6–24; 23/24/84/85 for 24–84.
- Fine bounds: 19,999/20,000/200,000/200,001 for 20,000–200,000; 9,999/10,000/50,000/50,001 for 10,000–50,000; 49,999/50,000/500,000/500,001 for 50,000–500,000.

## Questions for legal review

1. **“Forging, unauthorizedly manufacturing”**: forms of conduct and assessment of “unauthorized manufacturing”.
2. **“Other invoices usable for export tax refund or tax deduction”**: scope.
3. **“Huge quantity”, “especially huge quantity”, “serious circumstances”**: amount and circumstance standards.
4. **Confiscation of property**: scope and enforcement (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 209 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForgedInvoicesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ForgedInvoicesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
