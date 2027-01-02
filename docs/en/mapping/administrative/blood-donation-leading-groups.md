## Blood Donation Law Art. 7: Encouraging Leading Groups to Donate First

Article 7 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides that the State encourages State functionaries, active-duty servicemen and college students to take the lead in blood donation and set an example for a new social trend.

Module `CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`, namespace `CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 (encouraging leading groups) | State encourages State functionaries, active-duty servicemen and college students to donate first ∧ set an example for a new social trend → Art. 7 holds. | `art7_leading_groups_iff`, `art7_leading_groups_negated_iff`, `art7_leading_groups_edges` |

**Not included.** Specific findings on encouragement measures, status of the three groups and exemplary effect are left to external facts or authoritative interpretation.

**Usage note.** Art. 7 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LeadingGroups.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-leading-groups.json`](../../../../data/semantic_coverage/blood-donation-leading-groups.json).
