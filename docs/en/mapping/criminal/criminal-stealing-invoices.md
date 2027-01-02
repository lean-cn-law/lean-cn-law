## Criminal Law Art. 210: stealing or fraudulently obtaining VAT special invoices

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 210: stealing VAT special invoices or other invoices that can be used to defraud export tax refunds or deduct tax: convicted and punished under Article 264. Obtaining by deception VAT special invoices or other invoices that can be used to defraud export tax refunds or deduct tax: convicted and punished under Article 266.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.StealingInvoicesCrime` · namespace `CnLaw.Semantics.CriminalStealingInvoices`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 210 para. 1 (stealing invoices) | Steals ∧ VAT special invoices or other invoices usable for export tax refund or tax deduction → convicted and punished under Article 264. | `art210_paragraph_one_elements_iff`, `art210_paragraph_one_elements_negated_iff`, `art210_paragraph_one_elements_edges` |
| Article 210 para. 2 (obtaining by deception) | Uses deception ∧ obtains VAT special invoices or other invoices usable for export tax refund or tax deduction → convicted and punished under Article 266. | `art210_paragraph_two_elements_iff`, `art210_paragraph_two_elements_negated_iff`, `art210_paragraph_two_elements_edges` |

**Outside this module.** The assessment of “stealing”, “obtaining by deception” and “VAT special invoices or other invoices usable for export tax refund or tax deduction”; the quantitative standards and sentencing of Articles 264 and 266 — all determined by external norms or facts.

**Scope note.** Each paragraph's elements are a two-way conjunction, referring respectively to Article 264 (theft) and Article 266 (fraud). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingInvoicesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingInvoicesCrime.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第210条.md`; national coverage entries are in [`data/semantic_coverage/criminal-stealing-invoices.json`](../../../../data/semantic_coverage/criminal-stealing-invoices.json).
