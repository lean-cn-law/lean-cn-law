## Criminal Law Art. 162-1: concealing or intentionally destroying accounting documents

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 162-1: concealing or intentionally destroying accounting vouchers, account books or financial reports that shall be kept according to law, in serious circumstances: up to five years or criminal detention, and/or a fine of 20,000–200,000 yuan. Where a unit commits the crime in the preceding paragraph: the unit shall be fined and directly responsible personnel punished under the preceding paragraph.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime` · namespace `CnLaw.Semantics.CriminalAccountingDocuments`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 162-1 para. 1 (elements) | Conceals or intentionally destroys accounting vouchers, account books or financial reports required to be kept by law ∧ serious circumstances → elements established. | `art162_1_elements_iff`, `art162_1_elements_negated_iff`, `art162_1_elements_edges` |
| Article 162-1 para. 1 fixed-term bounds | Up to five years = 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled. | `art162_1_fixed_term_bounds_iff`, `art162_1_fixed_term_bounds_negated_iff`, `art162_1_fixed_term_bounds_edges` |
| Article 162-1 para. 1 fine bounds | 20,000–200,000 yuan (inclusive). | `art162_1_fine_bounds_iff`, `art162_1_fine_bounds_negated_iff`, `art162_1_fine_bounds_edges` |
| Article 162-1 para. 2 (unit crime) | Unit commits para. 1 crime → unit fined and directly responsible personnel punished per para. 1. | `art162_1_unit_crime_iff`, `art162_1_unit_crime_negated_iff`, `art162_1_unit_crime_edges` |

**Outside this module.** The assessment of “concealing or intentionally destroying”, “accounting vouchers, account books or financial reports required to be kept by law”, “serious circumstances” and “directly responsible personnel in charge”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The para. 1 elements are a two-way conjunction; fixed-term months follow Articles 45 and 99 (6–60); the fine follows Article 99 (closed interval 20,000–200,000 yuan); para. 2 is unit crime. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第162条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-accounting-documents.json`](../../../../data/semantic_coverage/criminal-accounting-documents.json).
