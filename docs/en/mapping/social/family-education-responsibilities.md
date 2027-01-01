## Family Education Promotion Law Art. 4: duty-bearers and support for family education

The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01), Article 4: parents or other guardians of minors are responsible for implementing family education; the State and society provide guidance, support and services for family education; state staff shall take the lead in building good family traditions and perform family education responsibilities.

Module `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`, namespace `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`. Distinct from the existing `FamilyEducation` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 4(1) | Parents or other guardians of minors ∧ responsible for implementing family education → Article 4(1) satisfied. | `art4_parent_guardian_responsibility_iff`, `art4_parent_guardian_responsibility_negated_iff`, `art4_parent_guardian_responsibility_edges` |
| Article 4(2) | State provides guidance/support/services ∧ society provides guidance/support/services → Article 4(2) satisfied. | `art4_state_society_support_iff`, `art4_state_society_support_negated_iff`, `art4_state_society_support_edges` |
| Article 4(3) | State staff lead in good family traditions ∧ perform family education responsibility → Article 4(3) satisfied. | `art4_state_staff_leading_role_iff`, `art4_state_staff_leading_role_negated_iff`, `art4_state_staff_leading_role_edges` |

**Outside this module.** The assessment of guardian scope, state/society guidance and support, and state staff's family traditions and responsibilities — all determined by external norms or facts.

**Scope note.** Article 4 is verified in three paragraphs, each a two-way conjunction. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_06_028/articles/第004条.md`; national coverage entries are in [`data/semantic_coverage/family-education-responsibilities.json`](../../../../data/semantic_coverage/family-education-responsibilities.json).
