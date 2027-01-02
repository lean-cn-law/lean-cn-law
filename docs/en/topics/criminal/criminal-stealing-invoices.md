# Stealing or fraudulently obtaining VAT special invoices: elements and offence referral under Criminal Law Art. 210

[中文](../../../topics/criminal/criminal-stealing-invoices.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/StealingInvoicesCrime.lean) · [Mapping](../../mapping/criminal/criminal-stealing-invoices.md)

Article 210 of the Criminal Law provides: stealing VAT special invoices or other invoices that can be used to defraud export tax refunds or deduct tax — convicted and punished under Article 264. Obtaining by deception VAT special invoices or other invoices that can be used to defraud export tax refunds or deduct tax — convicted and punished under Article 266.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 210.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “stealing”, “obtaining by deception” and “VAT special invoices or other invoices usable for export tax refund or tax deduction”; the quantitative standards and sentencing of Articles 264 and 266.

## Boundaries proved by the model

- **Article 210 para. 1 (stealing invoices)**: steals ∧ VAT special invoices or other invoices usable for export tax refund or tax deduction → convicted and punished under Article 264.
- **Article 210 para. 2 (obtaining by deception)**: uses deception ∧ obtains VAT special invoices or other invoices usable for export tax refund or tax deduction → convicted and punished under Article 266.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → referral established.

## Questions for legal review

1. **“Stealing”**: forms of conduct.
2. **“Obtaining by deception”**: forms of conduct.
3. **“Other invoices usable for export tax refund or tax deduction”**: scope.
4. **Interaction with Articles 264 and 266**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 210 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingInvoicesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingInvoicesCrime.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
