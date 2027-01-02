## Criminal Law Art. 24: voluntary desistance from crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 24: voluntarily abandoning a crime, or voluntarily and effectively preventing the result of the crime, in the course of committing it, constitutes voluntary desistance (犯罪中止). For the desisting offender, where no harm is caused, punishment shall be exempted; where harm is caused, punishment shall be mitigated.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.VoluntaryDesistanceCrime` · namespace `CnLaw.Semantics.CriminalVoluntaryDesistance`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 24 para. 1 (elements) | Crime in progress ∧ (voluntarily abandons the crime ∨ voluntarily and effectively prevents the result) → voluntary desistance established. | `art24_elements_iff`, `art24_elements_negated_iff`, `art24_elements_edges` |
| Article 24 para. 2 (disposition tiers) | Voluntary desistance established ∧ no harm caused → punishment shall be exempted; voluntary desistance established ∧ harm caused → punishment shall be mitigated; the tiers are exclusive. | `art24_disposition_tiers_iff`, `art24_disposition_tiers_negated_iff`, `art24_disposition_tiers_exclusive`, `art24_disposition_tiers_edges` |

**Outside this module.** The assessment of “in the course of committing the crime”, “voluntarily abandoning the crime”, “voluntarily and effectively preventing the result” and “causing harm”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts. The article concerns only the principles of punishment (exemption, mitigation), not fixed-term months.

**Scope note.** The elements of Article 24 are “crime in progress ∧ (voluntarily abandons the crime ∨ voluntarily and effectively prevents the result)”; the disposition tiers are “no harm → exemption” and “harm → mitigation” (mutually exclusive). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VoluntaryDesistanceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VoluntaryDesistanceCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第024条.md`; national coverage entries are in [`data/semantic_coverage/criminal-voluntary-desistance.json`](../../../../data/semantic_coverage/criminal-voluntary-desistance.json).
