---

## Ecological Environment Code of the PRC, Arts. 102, 106 and 107: EIA approval and re-review notice linkage

[Ecological Environment Code of the PRC](https://flk.npc.gov.cn/) (`cn_07_001`), effective on 15 August 2026; checked on 15 December 2026.
This topic tracks legal review claim [#447](https://github.com/lean-cn-law/lean-cn-law/issues/447) and clue `fb68589a9788`.
Module `CnLaw.Semantics.Ecology.EcologicalCode.ReviewAnchors`, namespace `CnLaw.Semantics.EcologicalCode`.

| Provision | Verified scenario and conclusion | Public theorems |
| --- | --- | --- |
| Art. 102(2) | The eco-environment authority decides an EIA report within 60 days and an EIA form within 30 days of receipt and notifies the developer in writing; missing receipt or decision dates remain undetermined; day 60/30 and the next day are the endpoints. | `approvalDeadline_iff`, `approvalDeadline_unknown`, `approvalDeadline_boundary` |
| Art. 106(1) | After approval, a major change in nature, scale, location, process or pollution-control measures requires resubmission for approval; the chain is satisfied when there is no major change or resubmission occurs, and remains undetermined when resubmission is unknown. | `changeApprovalChain_iff`, `changeApprovalChain_unknown` |
| Art. 106(2) | The original approval department gives written notice of its review opinion within 10 days of receipt; day 10 is still in time, while silence or late notice on day 11 is overdue; missing dates remain undetermined. | `noticeWithinTen_iff`, `noticeTiming_boundary`, `noticeOverdue_iff_known`, `noticeTiming_unknown` |
| Art. 107 | A project starting more than five years after approval follows the re-review consent path; other projects follow lawful review and approval; starting without the applicable path violates the prohibition. Overdue silence is paired with three unverified candidate readings: express consent, deemed consent, and undetermined effect. | `mayStart107_iff`, `unlawfulStart107_iff`, `readingCandidates_pending`, `overdue_notice_reading_contrast`, `overdue_readings_disagree`, `open_readings_disagree` |

The synthetic regression uses receipt on day 100, observation on day 111, and no notice: day 110 is the deadline and day 111 is overdue. With re-review consent negated, the literal reading yields no permission to start, the deemed-consent reading yields permission to start, and the undetermined-effect reading preserves an undetermined status. For Art. 102, day 60 for a report, day 30 for a form, and the following day are checked with all other facts fixed. For Art. 106(1), only the major-change or resubmission fact changes; no major change triggers no duty, and unknown resubmission remains pending.

"More than five years from approval" is an externally verified calendar-year fact and is not converted into a fixed number of days; actual dates, service of the written notice and commencement facts require separate verification. This module proves only the logical structure of the listed conditions and the contrast among the three pending candidate readings. It does not decide which reading applies, does not enter the current rule set, and does not classify a `legislativeDefect`, `interpretiveGap`, or `constructiveLeave`. Review is requested on the consequence of overdue silence under Art. 106(2), its linkage with the commencement condition in Art. 107, and any supplementary rules. Independent Norm comparison and legal review have not yet been completed.
