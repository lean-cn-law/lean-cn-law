## Criminal Law Art. 43: execution of criminal detention and monthly home-visit days

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 43: offenders sentenced to criminal detention are executed by public security organs nearby. During execution, an offender sentenced to criminal detention may go home for one to two days each month; where the offender participates in labor, appropriate remuneration may be given.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DetentionHomeVisitDaysCrime` · namespace `CnLaw.Semantics.CriminalDetentionHomeVisitDays`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 43 para. 2 (monthly home-visit days) | The monthly home-visit days of an offender in criminal detention must be between 1 and 2 days (inclusive). | `art43_home_visit_days_bounds_iff`, `art43_home_visit_days_bounds_negated_iff`, `art43_home_visit_days_bounds_edges` |

**Outside this module.** Discretion whether to permit home visits (“may”), appropriate remuneration for labor, and execution arrangements by public security organs nearby; the Article 42 detention term and Article 44 term credit — all determined by external norms or facts.

**Scope note.** The day range of “may go home for one to two days each month” in Article 43 para. 2 is the closed interval [1, 2] days (inclusive). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionHomeVisitDaysCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionHomeVisitDaysCrime.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第043条.md`; national coverage entries are in [`data/semantic_coverage/criminal-detention-home-visit-days.json`](../../../../data/semantic_coverage/criminal-detention-home-visit-days.json).
