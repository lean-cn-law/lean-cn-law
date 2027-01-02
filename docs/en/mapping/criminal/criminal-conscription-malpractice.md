## Criminal Law Art. 374: accepting or transporting unqualified recruits

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 374: engaging in favouritism and malpractice in conscription work, accepting or transporting unqualified recruits, if the circumstances are serious: up to three years or criminal detention; causing particularly serious consequences: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ConscriptionMalpracticeCrime` · namespace `CnLaw.Semantics.CriminalConscriptionMalpractice`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 374 (elements) | Engages in favouritism and malpractice in conscription work ∧ accepts or transports unqualified recruits ∧ serious circumstances → elements established. | `art374_elements_iff`, `art374_elements_negated_iff`, `art374_elements_edges` |
| Article 374 (two penalty tiers) | Elements established ∧ no particularly serious consequences → basic tier (up to three years or criminal detention); elements established ∧ particularly serious consequences → aggravated tier (three to seven years); the tiers are exclusive. | `art374_penalty_tiers_iff`, `art374_penalty_tiers_negated_iff`, `art374_penalty_tiers_exclusive`, `art374_penalty_tiers_edges` |
| Article 374 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art374_basic_fixed_term_bounds_iff`, `art374_basic_fixed_term_bounds_negated_iff`, `art374_basic_fixed_term_bounds_edges` |
| Article 374 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art374_aggravated_fixed_term_bounds_iff`, `art374_aggravated_fixed_term_bounds_negated_iff`, `art374_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “conscription work”, “favouritism and malpractice”, “unqualified recruits”, “serious circumstances” and “particularly serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 374 are “favouritism and malpractice in conscription work ∧ accepts or transports unqualified recruits ∧ serious circumstances”; the penalty has a basic and a particularly-serious-consequences tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConscriptionMalpracticeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (see CI for the commit); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConscriptionMalpracticeCrime.lean --check-downstream` (51 candidates generated, 24 sampled locally under the default cap, all 24 valid and killed). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第374条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-conscription-malpractice.json`](../../../../data/semantic_coverage/criminal-conscription-malpractice.json).
