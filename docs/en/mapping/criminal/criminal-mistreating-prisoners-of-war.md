## Criminal Law Art. 448: mistreating prisoners of war

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 448: mistreating prisoners of war, in vile circumstances: up to three years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.MistreatingPrisonersOfWarCrime` · namespace `CnLaw.Semantics.CriminalMistreatingPrisonersOfWar`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 448 (elements) | Mistreats prisoners of war ∧ vile circumstances → elements established. | `art448_elements_iff`, `art448_elements_negated_iff`, `art448_elements_edges` |
| Article 448 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); the only penalty provided is up to three years. | `art448_fixed_term_bounds_iff`, `art448_fixed_term_bounds_negated_iff`, `art448_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “prisoners of war”, “mistreating” and “vile circumstances”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 448 are “mistreats prisoners of war ∧ vile circumstances”; the only penalty provided is up to three years (no criminal detention); fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MistreatingPrisonersOfWarCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MistreatingPrisonersOfWarCrime.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; killed 19/19, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第448条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-mistreating-prisoners-of-war.json`](../../../../data/semantic_coverage/criminal-mistreating-prisoners-of-war.json).
