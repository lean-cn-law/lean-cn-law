## Criminal Law Art. 188: illegally issuing financial certificates

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 188: bank or other financial institution staff who, in violation of regulations, issue letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates for others, in serious circumstances: up to five years or criminal detention; in especially serious circumstances: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialCertificatesCrime` · namespace `CnLaw.Semantics.CriminalIllegalFinancialCertificates`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 188 para. 1 (elements) | Staff of a bank or other financial institution ∧ violates regulations by issuing letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates for others ∧ serious circumstances → elements established. | `art188_elements_iff`, `art188_elements_negated_iff`, `art188_elements_edges` |
| Article 188 para. 1 (two penalty tiers) | Elements established ∧ not especially serious → basic tier (up to five years or criminal detention); elements established ∧ especially serious circumstances → aggravated tier (five years or more); the tiers are exclusive. | `art188_penalty_tiers_iff`, `art188_penalty_tiers_negated_iff`, `art188_penalty_tiers_exclusive`, `art188_penalty_tiers_edges` |
| Article 188 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art188_basic_fixed_term_bounds_iff`, `art188_basic_fixed_term_bounds_negated_iff`, `art188_basic_fixed_term_bounds_edges` |
| Article 188 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art188_aggravated_fixed_term_bounds_iff`, `art188_aggravated_fixed_term_bounds_negated_iff`, `art188_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “staff of a bank or other financial institution”, “violating regulations”, “letters of credit or other letters of guarantee, bills, deposit certificates or credit certificates”, “serious circumstances” and “especially serious circumstances”; criminal detention; para. 2 unit crime; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 188 para. 1 are a three-way conjunction (the second aggregates the statutorily listed classes of certificates); the penalty has a basic and an especially-serious tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialCertificatesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialCertificatesCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第188条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-financial-certificates.json`](../../../../data/semantic_coverage/criminal-illegal-financial-certificates.json).
