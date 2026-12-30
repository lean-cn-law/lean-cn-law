## Criminal Law Art. 320: providing forged or altered entry-exit documents, selling entry-exit documents

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 320: providing others with forged or altered passports, visas or other entry-exit documents, or selling passports, visas or other entry-exit documents: up to five years and a fine; if the circumstances are serious: five years or more and a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EntryExitDocumentOffenses` · namespace `CnLaw.Semantics.CriminalEntryExitDocumentOffenses`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 320 (elements) | Provides others with forged or altered passports, visas or other entry-exit documents ∨ sells passports, visas or other entry-exit documents → elements established; not established only when neither act is established. | `art320_elements_iff`, `art320_elements_negated_iff`, `art320_elements_edges` |
| Article 320 (two penalty tiers) | Elements established ∧ not serious circumstances → basic tier (up to five years and a fine); elements established ∧ serious circumstances → aggravated tier (five years or more and a fine); the tiers are exclusive. | `art320_penalty_tiers_iff`, `art320_penalty_tiers_negated_iff`, `art320_penalty_tiers_exclusive`, `art320_penalty_tiers_edges` |
| Article 320 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); fine not modeled here. | `art320_basic_fixed_term_bounds_iff`, `art320_basic_fixed_term_bounds_negated_iff`, `art320_basic_fixed_term_bounds_edges` |
| Article 320 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive); fine not modeled here. | `art320_aggravated_fixed_term_bounds_iff`, `art320_aggravated_fixed_term_bounds_negated_iff`, `art320_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “forged or altered”, “entry-exit documents”, “providing others”, “selling” and “serious circumstances”, and the amount of fines; surrender, meritorious service, combined punishment and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 320 are two alternative acts; the penalty has a basic and an aggravated tier (mutually exclusive), with no criminal detention or public surveillance; fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntryExitDocumentOffenses`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EntryExitDocumentOffenses.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第320条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-entry-exit-document-offenses.json`](../../../../data/semantic_coverage/criminal-entry-exit-document-offenses.json).
