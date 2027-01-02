## Criminal Law Art. 418: favouritism and malpractice in recruiting civil servants or students

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 418: state organ personnel who engage in favouritism and malpractice in recruiting civil servants or students, if the circumstances are serious: up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RecruitmentFavoritismCrime` · namespace `CnLaw.Semantics.CriminalRecruitmentFavoritism`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 418 (elements) | (Engages in favouritism and malpractice in recruiting civil servants ∨ engages in favouritism and malpractice in recruiting students) ∧ serious circumstances → elements established. | `art418_elements_iff`, `art418_elements_negated_iff`, `art418_elements_edges` |
| Article 418 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art418_fixed_term_bounds_iff`, `art418_fixed_term_bounds_negated_iff`, `art418_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state organ personnel”, “recruiting civil servants or students”, “favouritism and malpractice” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 418 are “(favouritism in civil servant recruitment ∨ favouritism in student recruitment) ∧ serious circumstances”; the sanction is up to three years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RecruitmentFavoritismCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RecruitmentFavoritismCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第418条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-recruitment-favoritism.json`](../../../../data/semantic_coverage/criminal-recruitment-favoritism.json).
