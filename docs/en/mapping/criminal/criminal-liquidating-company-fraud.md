## Criminal Law Art. 162: impairing liquidation

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 162: when a company or enterprise is being liquidated, concealing property, making false entries in the balance sheet or property inventory, or distributing company or enterprise property before debts are paid, seriously harming the interests of creditors or others: for the directly responsible persons in charge and other directly responsible personnel, up to five years or criminal detention, and/or a fine of 20,000 yuan or more but 200,000 yuan or less. Articles 45 and 99 support the month and fine bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LiquidatingCompanyFraudCrime` · namespace `CnLaw.Semantics.CriminalLiquidatingCompanyFraud`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 162 (elements) | Company or enterprise being liquidated ∧ acts of concealing property, false entries or distribution before debts are paid ∧ seriously harms creditors or others ∧ punishable subject is the directly responsible personnel → elements established. | `art162_elements_iff`, `art162_elements_negated_iff`, `art162_elements_edges` |
| Article 162 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art162_fixed_term_bounds_iff`, `art162_fixed_term_bounds_negated_iff`, `art162_fixed_term_bounds_edges` |
| Article 162 fine bounds | 2,000,000 fen to 20,000,000 fen (20,000 yuan or more up to 200,000 yuan, inclusive; 1 yuan = 100 fen); the choice between combined and sole fine not modeled here. | `art162_fine_bounds_iff`, `art162_fine_bounds_negated_iff`, `art162_fine_bounds_edges` |

**Outside this module.** The assessment of “company or enterprise being liquidated”, “concealing property”, “false entries”, “distribution before debts are paid”, “seriously harming creditors or others” and “directly responsible persons in charge and other directly responsible personnel”; criminal detention; the choice between combined and sole fine; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 162 are a four-way conjunction (the second element aggregates the statutorily listed acts); fixed-term months follow Articles 45 and 99 (6–60); the fine band follows Article 99 inclusiveness as 2,000,000–20,000,000 fen. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LiquidatingCompanyFraudCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LiquidatingCompanyFraudCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第162条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-liquidating-company-fraud.json`](../../../../data/semantic_coverage/criminal-liquidating-company-fraud.json).
