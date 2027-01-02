## Red Cross Law Art. 3: Individual and Group Members, Volunteer Service and Youth Work

Article 3 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) sets out in four paragraphs individual membership, group membership, encouragement of volunteer service and support for school youth work.

Module `CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`, namespace `CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3(1) (individual membership) | PRC citizen ∧ recognises the Charter and pays dues ∧ voluntarily joins → paragraph 1 holds. | `art3_individual_membership_iff`, `art3_individual_membership_negated_iff`, `art3_individual_membership_edges` |
| Art. 3(2) (group membership) | Enterprise, public institution or relevant group ∧ applies ∧ becomes a group member → paragraph 2 holds. | `art3_group_membership_iff`, `art3_group_membership_negated_iff`, `art3_group_membership_edges` |
| Art. 3(3) (volunteer service) | State encourages natural persons, legal persons and other organisations to participate in Red Cross volunteer service → paragraph 3 holds. | `art3_volunteer_encouragement_iff`, `art3_volunteer_encouragement_negated_iff`, `art3_volunteer_encouragement_edges` |
| Art. 3(4) (youth work) | State supports Red Cross youth work in schools → paragraph 4 holds. | `art3_youth_work_support_iff`, `art3_youth_work_support_negated_iff`, `art3_youth_work_support_edges` |

**Not included.** Specific findings on citizenship, recognition of the Charter, payment of dues, application, group membership and encouragement/support measures are left to external facts or authoritative interpretation; "may voluntarily join" and "may become" are discretionary and marked by input facts.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/MembershipAndVolunteers.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-membership-volunteers.json`](../../../../data/semantic_coverage/red-cross-membership-volunteers.json).
