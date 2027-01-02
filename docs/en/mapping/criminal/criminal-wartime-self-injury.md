## Criminal Law Art. 434: self-inflicted injury in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 434: in wartime, injuring oneself to evade military duties: up to three years; if the circumstances are serious: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeSelfInjuryCrime` · namespace `CnLaw.Semantics.CriminalWartimeSelfInjury`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 434 (elements) | In wartime ∧ injures oneself ∧ evades military duties → elements established. | `art434_elements_iff`, `art434_elements_negated_iff`, `art434_elements_edges` |
| Article 434 (two penalty tiers) | Elements established ∧ not serious circumstances → basic tier (up to three years); elements established ∧ serious circumstances → aggravated tier (three to seven years); the tiers are exclusive. | `art434_penalty_tiers_iff`, `art434_penalty_tiers_negated_iff`, `art434_penalty_tiers_exclusive`, `art434_penalty_tiers_edges` |
| Article 434 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); the basic tier does not include criminal detention. | `art434_basic_fixed_term_bounds_iff`, `art434_basic_fixed_term_bounds_negated_iff`, `art434_basic_fixed_term_bounds_edges` |
| Article 434 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art434_aggravated_fixed_term_bounds_iff`, `art434_aggravated_fixed_term_bounds_negated_iff`, `art434_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “injuring oneself”, “evading military duties” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 434 are a three-way conjunction; the penalty has a basic and an aggravated tier (mutually exclusive); the basic tier provides only up to three years (no criminal detention); fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeSelfInjuryCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeSelfInjuryCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第434条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-self-injury.json`](../../../../data/semantic_coverage/criminal-wartime-self-injury.json).
