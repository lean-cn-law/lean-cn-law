## Criminal Law Art. 444: intentionally abandoning wounded or sick soldiers on the battlefield

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 444: intentionally abandoning wounded or sick soldiers on the battlefield, in vile circumstances: for the directly responsible persons, up to five years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWoundedSoldiersCrime` · namespace `CnLaw.Semantics.CriminalAbandoningWoundedSoldiers`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 444 (elements) | Intentionally abandons wounded or sick soldiers on the battlefield ∧ vile circumstances → elements established (punishable subject: directly responsible persons). | `art444_elements_iff`, `art444_elements_negated_iff`, `art444_elements_edges` |
| Article 444 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); the only penalty provided is up to five years. | `art444_fixed_term_bounds_iff`, `art444_fixed_term_bounds_negated_iff`, `art444_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “battlefield”, “intentionally abandoning”, “wounded or sick soldiers”, “vile circumstances” and “directly responsible persons”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 444 are a three-way conjunction; the punishable subject is the directly responsible persons; the only penalty provided is up to five years; fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWoundedSoldiersCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWoundedSoldiersCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第444条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abandoning-wounded-soldiers.json`](../../../../data/semantic_coverage/criminal-abandoning-wounded-soldiers.json).
