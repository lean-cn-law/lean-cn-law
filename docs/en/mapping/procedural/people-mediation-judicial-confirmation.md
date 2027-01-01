## People's Mediation Law Art. 33: Judicial Confirmation, Enforcement Application and Remedies After Invalidity Confirmation

Article 33 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides for joint application for judicial confirmation within 30 days of the agreement's effectiveness, timely court review and confirmation of validity, application for enforcement where a party refuses or fails to perform after confirmation of validity, and remedies of modification/new agreement via people's mediation or lawsuit after confirmation of invalidity.

Module `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 33(1) first part (application) | Both deem necessary ∧ within 30 days of effectiveness (`daysSinceAgreementEffective ≤ 30`) ∧ joint application → requirement holds. | `art33_confirmation_application_iff`, `art33_confirmation_application_negated_iff`, `art33_confirmation_application_edges` |
| Art. 33(1) second part (court review) | Court timely reviews and confirms validity per law → requirement holds. | `art33_court_review_iff`, `art33_court_review_negated_iff`, `art33_court_review_edges` |
| Art. 33(2) (enforcement application) | Not confirmed valid ∨ no refusal/incomplete performance ∨ may apply for enforcement → paragraph 2 holds. | `art33_enforcement_application_iff`, `art33_enforcement_application_negated_iff`, `art33_enforcement_application_edges` |
| Art. 33(3) (remedies) | Not confirmed invalid ∨ may modify/make new agreement via mediation or sue → paragraph 3 holds. | `art33_invalidity_remedies_iff`, `art33_invalidity_remedies_negated_iff`, `art33_invalidity_remedies_edges` |

**Not included.** Specific findings on necessity, joint application, review/confirmation, refusal/incomplete performance and remedies are left to external facts or authoritative interpretation; "may" is permissive. The 30 days is modeled with an exact `Nat` count (≤ 30); day 30 holds, day 31 does not.

**Usage note.** The paragraphs and parts are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/JudicialConfirmation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第033条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-judicial-confirmation.json`](../../../../data/semantic_coverage/people-mediation-judicial-confirmation.json).
