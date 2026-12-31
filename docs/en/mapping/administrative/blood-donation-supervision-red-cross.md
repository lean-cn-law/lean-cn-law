## Blood Donation Law Art. 4: Health Department Supervision and Red Cross Participation

Article 4 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides in two paragraphs that health administrative departments of people's governments at county level and above supervise blood donation work, and Red Cross societies at all levels participate in and promote blood donation work according to law.

Module `CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`, namespace `CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4(1) (health department supervision) | Health department at county level or above ∧ supervises blood donation work → paragraph 1 holds. | `art4_health_department_supervision_iff`, `art4_health_department_supervision_negated_iff`, `art4_health_department_supervision_edges` |
| Art. 4(2) (Red Cross participation) | Red Cross societies at all levels ∧ participates in and promotes blood donation work per law → paragraph 2 holds. | `art4_red_cross_participation_iff`, `art4_red_cross_participation_negated_iff`, `art4_red_cross_participation_edges` |

**Not included.** Determining the level of the administrative department, standing of the Red Cross, supervision and participation are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionAndRedCross.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-supervision-red-cross.json`](../../../../data/semantic_coverage/blood-donation-supervision-red-cross.json).
