## Anti-Telecom Fraud Law Art. 31: prohibition of illegal card/account trading, credit restrictions and appeals

[Anti-Telecom and Online Fraud Law of the PRC, Article 31](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01).

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions` · namespace `CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Paragraph 1 | A covered actor engages in one or more prohibited acts. | `art31_prohibited_card_account_acts_iff`, `art31_prohibited_card_account_acts_negated_iff`, `art31_prohibited_card_account_acts_edges` |
| Identified parties | A covered actor or organizer has the requisite identification. | `art31_recognized_subject_iff`, `art31_recognized_subject_negated_iff`, `art31_recognized_subject_edges` |
| Statutory scope | Either ground suffices. | `art31_subject_scope_iff`, `art31_subject_scope_negated_iff`, `art31_subject_scope_edges`, `art31_penalty_sufficient_for_scope` |
| Review record | Both submission and approval are recorded. | `art31_report_and_approval_iff`, `art31_report_and_approval_negated_iff`, `art31_report_and_approval_edges` |
| Implementation | A credit entry or a restrictive measure has occurred. | `art31_measures_observed_iff`, `art31_measures_observed_negated_iff`, `art31_measures_observed_edges`, `art31_distinct_grounds_pending_review` |
| Right to appeal | Either objection suffices, independently of filing and channels. | `art31_appeal_right_iff`, `art31_appeal_right_negated_iff`, `art31_appeal_right_edges`, `art31_appeal_independent` |
| Institutional performance | Channels, credit repair and remedies are all in place. | `art31_remedy_system_iff`, `art31_remedy_system_negated_iff`, `art31_remedy_system_edges` |

Paragraph 1 checks prohibited conduct involving cards, accounts, lines and similar resources, including real-name verification assistance and opening accounts by impersonation or a fictitious agency relationship. Paragraph 2 preserves two grounds. One covers an actor under paragraph 1 or a related organizer identified as such by a public security organ at or above the level of a city divided into districts. The other covers a person previously subjected to criminal punishment for telecom or online fraud or an associated crime. Either brings the person or entity within the statutory scope, subject to applicable national rules.

The procedural query tracks submission and approval. The implementation query reports whether a credit entry or restrictive measure has occurred. Prior written notice and each measure remain distinct observations. Eligibility cannot dispense with review. These observations do not establish overall legality.

An objection to either the identification or the measures suffices to appeal. Filing is recorded separately. The authorities must maintain effective channels, credit repair and remedies. Failure to do so cannot remove the right.

[The implementing measures on joint disciplinary action](https://www.miit.gov.cn/zcfg/qtl/art/2025/art_a448c137a4e3435f89362ba62c71346e.html) took effect on 1 December 2024. Articles 9, 11, 13 and 14 inform the scenarios below. The model leaves out their detailed thresholds, tiers, durations, full reporting and notice procedures, appeals for expired measures still in effect, and removal procedures.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第031条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json`](../../../../data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json).
