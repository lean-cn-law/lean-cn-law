## People's Mediation Law Art. 10: Statistics and Notification by County Judicial Administration Departments

Article 10 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) requires county-level people's government judicial administration departments to compile statistics on the establishment of people's mediation committees within their regions and timely notify the local basic-level people's court of committees and personnel composition and adjustments.

Module `CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 10 (statistics and notification) | Statistics on establishment ∧ timely notification of composition/adjustments → Art. 10 holds. | `art10_statistics_and_notification_iff`, `art10_statistics_and_notification_negated_iff`, `art10_statistics_and_notification_edges` |

**Not included.** Specific findings on scope of statistics and notification are left to external facts or authoritative interpretation.

**Usage note.** Art. 10 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StatisticsAndNotification.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第010条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-statistics-notification.json`](../../../../data/semantic_coverage/people-mediation-statistics-notification.json).
