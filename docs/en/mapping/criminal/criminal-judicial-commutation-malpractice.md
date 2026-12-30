## Criminal Law Art. 401: malpractice in commutation, parole or temporary execution outside prison

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 401: judicial officers who engage in favouritism and malpractice by granting commutation, parole or temporary execution outside prison to prisoners who do not meet the conditions: up to three years or criminal detention; if the circumstances are serious: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.JudicialCommutationMalpracticeCrime` · namespace `CnLaw.Semantics.CriminalJudicialCommutationMalpractice`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 401 (elements) | Judicial officer engages in favouritism and malpractice ∧ prisoner does not meet the conditions for commutation, parole or temporary execution ∧ grants commutation, parole or temporary execution → elements established. | `art401_elements_iff`, `art401_elements_negated_iff`, `art401_elements_edges` |
| Article 401 (two penalty tiers) | Elements established ∧ not serious circumstances → basic tier (up to three years or criminal detention); elements established ∧ serious circumstances → aggravated tier (three to seven years); the tiers are exclusive. | `art401_penalty_tiers_iff`, `art401_penalty_tiers_negated_iff`, `art401_penalty_tiers_exclusive`, `art401_penalty_tiers_edges` |
| Article 401 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art401_basic_fixed_term_bounds_iff`, `art401_basic_fixed_term_bounds_negated_iff`, `art401_basic_fixed_term_bounds_edges` |
| Article 401 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art401_aggravated_fixed_term_bounds_iff`, `art401_aggravated_fixed_term_bounds_negated_iff`, `art401_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “judicial officer”, “favouritism and malpractice”, “prisoners who do not meet the conditions for commutation, parole or temporary execution” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 401 are a three-way conjunction (favouritism and malpractice by a judicial officer ∧ prisoner does not meet the conditions ∧ grants commutation, parole or temporary execution); the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JudicialCommutationMalpracticeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JudicialCommutationMalpracticeCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第401条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-judicial-commutation-malpractice.json`](../../../../data/semantic_coverage/criminal-judicial-commutation-malpractice.json).
