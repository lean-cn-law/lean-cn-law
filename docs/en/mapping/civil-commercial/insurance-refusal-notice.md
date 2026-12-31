## Insurance Law Art. 24: Refusal Notice and Reasons

Article 24 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) provides that where, after assessment under Art. 23, a claim does not fall within insurance liability, the insurer shall, within three days of the assessment, issue a notice refusing indemnity or benefit and state the reasons.

Module `CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 (refusal notice) | Assessment made under Art. 23 ∧ does not belong to insurance liability ∧ within three days of assessment (`daysSinceAssessment ≤ 3`) ∧ issues written notice refusing indemnity or benefit ∧ states reasons → Art. 24 holds. | `art24_refusal_notice_iff`, `art24_refusal_notice_negated_iff`, `art24_refusal_notice_edges` |

**Not included.** Determining the assessment, liability, notice and reasons is left to external facts or authoritative interpretation; the three-day period uses exact integer days and boundary examples cover day 3 and day 4.

**Usage note.** Art. 24 is a conjunction of five requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/RefusalNotice.lean --check-downstream` (21 candidates: 21 valid, 0 invalid; 21/21 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/insurance-refusal-notice.json`](../../../../data/semantic_coverage/insurance-refusal-notice.json).
