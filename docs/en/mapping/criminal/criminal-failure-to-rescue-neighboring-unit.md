## Criminal Law Art. 429: refusing to rescue a neighboring unit

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 429: on the battlefield, knowing that a neighboring unit is in a critical situation and has requested rescue, being able to rescue but failing to do so, causing major losses to the neighboring unit: for commanders, up to five years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FailureToRescueNeighboringUnitCrime` · namespace `CnLaw.Semantics.CriminalFailureToRescueNeighboringUnit`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 429 (elements) | Knows the neighboring unit is in a critical situation ∧ the unit requests rescue ∧ is able to rescue ∧ fails to rescue ∧ causes major losses to the neighboring unit → elements established (punishable subject: commanders). | `art429_elements_iff`, `art429_elements_negated_iff`, `art429_elements_edges` |
| Article 429 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); the only penalty provided is up to five years. | `art429_fixed_term_bounds_iff`, `art429_fixed_term_bounds_negated_iff`, `art429_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “battlefield”, “neighboring unit”, “critical situation”, “request for rescue”, “able to rescue”, “fails to rescue”, “major losses” and “commanders”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 429 are a five-way conjunction; the punishable subject is commanders; the only penalty provided is up to five years; fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FailureToRescueNeighboringUnitCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FailureToRescueNeighboringUnitCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第429条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-failure-to-rescue-neighboring-unit.json`](../../../../data/semantic_coverage/criminal-failure-to-rescue-neighboring-unit.json).
