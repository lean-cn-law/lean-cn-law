## Criminal Law Art. 88: cases not subject to the limitation period

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 88: after the people's procuratorate, public security organ or state security organ has filed a case for investigation, or the people's court has accepted the case, if the offender evades investigation or trial, the case is not subject to the limitation period. Where a victim files a complaint within the limitation period, and the people's court, people's procuratorate or public security organ should file a case but does not, the case is not subject to the limitation period.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LimitationExemptionCrime` · namespace `CnLaw.Semantics.CriminalLimitationExemption`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 88 para. 1 (evading investigation or trial) | (Case filed for investigation or accepted) ∧ evades investigation or trial → not subject to the limitation period. | `art88_evasion_exemption_iff`, `art88_evasion_exemption_negated_iff`, `art88_evasion_exemption_edges` |
| Article 88 para. 2 (victim complaint without filing) | Victim complains within the limitation period ∧ should file but does not → not subject to the limitation period. | `art88_complaint_exemption_iff`, `art88_complaint_exemption_negated_iff`, `art88_complaint_exemption_edges` |

**Outside this module.** The assessment of “filing a case for investigation”, “accepting the case”, “evading investigation or trial”, “within the limitation period” and “should file but does not”; the Article 87 limitation periods themselves; Article 89 commencement and interruption — all determined by external norms or facts.

**Scope note.** Paragraph 1 is “(case filed for investigation or accepted) ∧ evades investigation or trial”; paragraph 2 is “victim complains within the limitation period ∧ should file but does not”; both paras. lead to “not subject to the limitation period”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationExemptionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationExemptionCrime.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第088条.md`; national coverage entries are in [`data/semantic_coverage/criminal-limitation-exemption.json`](../../../../data/semantic_coverage/criminal-limitation-exemption.json).
