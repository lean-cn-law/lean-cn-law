## Criminal Law Art. 89: commencement and restart of the limitation period

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 89: the limitation period runs from the date of the crime; where the criminal act is continuous or continuing, it runs from the date the act terminates. Where another crime is committed within the limitation period, the limitation period for the prior crime runs from the date of the later crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LimitationCommencementCrime` · namespace `CnLaw.Semantics.CriminalLimitationCommencement`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 89 para. 1 (commencement rule) | Criminal act continuous or continuing → runs from the date the act terminates; not continuous or continuing → runs from the date of the crime; the two rules are exclusive. | `art89_commencement_tiers_iff`, `art89_commencement_tiers_negated_iff`, `art89_commencement_tiers_exclusive`, `art89_commencement_tiers_edges` |
| Article 89 para. 2 (restart) | Another crime committed within the limitation period → prior limitation period runs from the date of the later crime; otherwise not restarted from the later crime; the two are exclusive. | `art89_restart_tiers_iff`, `art89_restart_tiers_negated_iff`, `art89_restart_tiers_exclusive`, `art89_restart_tiers_edges` |

**Outside this module.** The assessment of “continuous or continuing state”, “the date the act terminates” and “another crime committed within the limitation period”; the Article 87 limitation periods themselves; Article 88 cases not subject to the limitation period — all determined by external norms or facts.

**Scope note.** Article 89 para. 1 divides “runs from the date the act terminates” and “runs from the date of the crime” by whether the criminal act is continuous or continuing (mutually exclusive); para. 2 divides “runs from the date of the later crime” and “not restarted from the later crime” by whether another crime is committed within the limitation period (mutually exclusive). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationCommencementCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationCommencementCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第089条.md`; national coverage entries are in [`data/semantic_coverage/criminal-limitation-commencement.json`](../../../../data/semantic_coverage/criminal-limitation-commencement.json).
