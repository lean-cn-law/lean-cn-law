---

## Tests for bullying prevention and school social work

Articles 20 and 21 of the [Law on the Prevention of Juvenile Delinquency](https://www.hncourt.gov.cn/public/detail.php?id=183544), revised on 26 December 2020 and [effective from 1 June 2021](https://www.12371.cn/2020/12/27/ARTI1609033751952263.shtml). For theorems spanning both provisions, the coverage entry uses the first article shown in the row.

Module and theorem prefix `CnLaw.Semantics.Social.JuvenileEducation.BullyingPreventionAndSocialWork`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 20 | The education authority must establish a student bullying prevention and control system jointly with relevant departments. Unilateral action or consultation alone leaves a gap. | `system_gap_iff`, `joint_action_matters` |
| Art. 20 | Schools must strengthen daily safety management, improve procedures for detecting and addressing bullying, and thoroughly screen for relevant hazards. | `prevention_gap_iff`, `prevention_gap_excluded` |
| Art. 20 | Schools must promptly remove hazards that may lead to bullying. Failure to remove one when required, or late removal, leaves a gap. | `elimination_gap_iff`, `elimination_gap_excluded` |
| Art. 20 | A joint system or a lack of reported hazards cannot replace school screening. A hazard ruled out differs from one whose existence is uncertain. | `screening_without_known_hazard` |
| Art. 20 | Even after thorough screening, timely removal needs its own evidence. Uncertain timing does not establish delay. | `screening_without_timely_removal` |
| Art. 21 | The school may engage social workers for long-term or regular placements. A single event alone does not establish such an arrangement. | `placement_scope_iff`, `regular_visits` |
| Art. 21 | Check whether the plan includes assistance with moral, rule-of-law, life and mental health education and participation in preventing and addressing bullying and similar conduct. | `named_tasks_iff`, `named_tasks_excluded` |
| Art. 21 | Check both encouragement and support from the education authority for the specified arrangement. Hiring alone establishes neither measure. | `support_iff`, `support_excluded` |
| Arts. 21 and 20 | Even where all named tasks and both measures are covered, the school can still have a screening gap. | `support_and_screening` |
| Arts. 20 and 21 | Verify the edition and provision references for all three passages. | `bullying_prevention_sources` |
