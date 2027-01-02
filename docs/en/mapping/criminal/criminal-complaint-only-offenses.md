## Criminal Law Art. 98: handling only upon complaint

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 98: “handling only upon complaint” as used in this Law means that the case is handled only upon the victim's complaint. If the victim cannot complain because of coercion or intimidation, the people's procuratorate and the victim's close relatives may also complain.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ComplaintOnlyOffensesCrime` · namespace `CnLaw.Semantics.CriminalComplaintOnlyOffenses`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 98 para. 1 (two-tier split) | Complaint-only offence ∧ victim complains → handled upon complaint; complaint-only offence ∧ victim does not complain → not handled upon complaint; the tiers are exclusive. | `art98_complaint_tiers_iff`, `art98_complaint_tiers_negated_iff`, `art98_complaint_tiers_exclusive`, `art98_complaint_tiers_edges` |
| Article 98 para. 2 (other complainants) | Victim coerced or intimidated ∧ victim unable to complain → procuratorate and close relatives may also complain. | `art98_alternative_complaint_iff`, `art98_alternative_complaint_negated_iff`, `art98_alternative_complaint_edges` |

**Outside this module.** The assessment of “victim's complaint”, “coercion or intimidation making complaint impossible” and “the people's procuratorate and the victim's close relatives”; discretion of “may also complain” — all determined by external norms or facts.

**Scope note.** Paragraph 1 divides “handled upon complaint” and “not handled upon complaint” by whether the victim complains (mutually exclusive); the para. 2 “may also complain” is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ComplaintOnlyOffensesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ComplaintOnlyOffensesCrime.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; killed 19/19, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第098条.md`; national coverage entries are in [`data/semantic_coverage/criminal-complaint-only-offenses.json`](../../../../data/semantic_coverage/criminal-complaint-only-offenses.json).
