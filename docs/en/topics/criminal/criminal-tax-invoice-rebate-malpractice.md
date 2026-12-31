# Malpractice in invoice sale, tax deduction or export tax rebate; illegally providing export tax rebate certificates: elements and fixed-term bounds under Criminal Law Art. 405

[中文](../../../topics/criminal/criminal-tax-invoice-rebate-malpractice.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TaxInvoiceRebateMalpracticeCrime.lean) · [Mapping](../../mapping/criminal/criminal-tax-invoice-rebate-malpractice.md)

Article 405 of the Criminal Law has two paragraphs: paragraph 1 — tax authority personnel violating laws and administrative regulations and engaging in favouritism and malpractice in handling the sale of invoices, tax deduction or export tax rebate, causing major losses to state interests: up to five years or criminal detention; causing especially major losses: five years or more. Paragraph 2 — other state organ personnel violating state regulations and engaging in favouritism and malpractice in providing export goods declaration forms, export proceeds verification forms or other export tax rebate certificates, causing major losses to state interests: punished according to the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 405; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “tax authority personnel”, “other state organ personnel”, “favouritism and malpractice”, “invoice sale, tax deduction, export tax rebate work”, “export tax rebate certificates”, “major losses” and “especially major losses”; surrender, meritorious service, combined punishment; sentencing discretion; criminal detention; and the especially-major-losses tier under para. 2's reference.

## Boundaries proved by the model

- **Article 405 para. 1 (elements)**: tax authority personnel violate laws and administrative regulations ∧ engage in favouritism and malpractice in invoice sale, tax deduction or export tax rebate work ∧ cause major losses to state interests → elements established.
- **Article 405 para. 1 (two penalty tiers)**: elements established and no especially major losses → basic tier; elements established and especially major losses → aggravated tier; the tiers are exclusive.
- **Article 405 para. 1 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.
- **Article 405 para. 2 (elements)**: other state organ personnel violate state regulations ∧ engage in favouritism and malpractice in providing export tax rebate certificates ∧ cause major losses to state interests → elements established.
- **Article 405 para. 2 fixed-term bounds**: punished according to para. 1: checks only the 6–60 months basic tier; para. 1's especially-major-losses tier not modeled here.

## Examples and boundaries

- Three-way conjunctions in both paragraphs: any element negated → negated; an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially major losses are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Invoice sale, tax deduction, export tax rebate work”**: scope of work.
2. **“Other state organ personnel”**: scope (customs, foreign exchange, etc.).
3. **“Export tax rebate certificates”**: types and scope.
4. **“Major losses” and “especially major losses”**: the amount thresholds.
5. **Para. 2 “punished according to the preceding paragraph”**: whether it incorporates para. 1's especially-major-losses tier.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 405 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxInvoiceRebateMalpracticeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxInvoiceRebateMalpracticeCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
