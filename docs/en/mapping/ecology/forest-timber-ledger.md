---

## PRC Forest Law: timber ledger duty and liability linkage

[PRC Forest Law](https://flk.npc.gov.cn/) (revised 2019-12-28, effective 2020-07-01; national skeleton `law_id` `cn_07_002`; checked 2026-12-15).
Module `CnLaw.Semantics.Ecology.Forestry.TimberLedger`, theorem prefix `CnLaw.Semantics.Forestry`. Claimed in [legal-review Issue #447](https://github.com/lean-cn-law/lean-cn-law/issues/447).

| Provision | Scenario checked and result | Public theorems |
| --- | --- | --- |
| Art. 65, first sentence | A timber business/processing enterprise must establish an inbound/outbound ledger for raw materials and products; failure to do so establishes the breach state. | `ledgerDuty_iff`, `ledger_only_gap`, `timberCandidates_unverified`, `timberCandidates_disagree` |
| Art. 65, second sentence | No unit or individual may purchase, process or transport timber known to come from illegal sources such as illegal felling or excessive felling; conduct and knowledge elements are conjunctive and unknown knowledge is not presumed. | `illegalSourceBreach_iff` |
| Art. 66 | A county-or-higher forestry department has supervision/inspection and law-enforcement investigation duties within statutory scope; this alone creates no specific penalty type or range. | `supervisionAuthority_iff` |
| Art. 70(2) | Superior intervention requires a specific ground on which an administrative penalty decision ought to be made; a ledger breach without the Art. 65 second-sentence illegal-source element does not automatically trigger it. | `ledger_only_no_superior_sanction` |
| Art. 78 | Once illegal-source dealing is established, stop order and confiscation follow; the fine is capped at three times the timber price, unknown price remains undetermined, and the exact triple endpoint is included. | `art78Remedy_iff`, `art78_fine_boundaries`, `art78_unverified_price`, `illegal_source_triggers_art78`, `timberExamples` |

Synthetic regressions hold other facts fixed while varying enterprise status, ledger, knowledge, competent authority, price and proposed fine: with only a missing ledger and no illegal-source dealing, the within-module linkage-gap marker is established while Art. 78 remedies are not triggered; negated or undetermined knowledge leaves Art. 78 un-triggered or undetermined; a fine at exactly 3x is permitted, 3x+1 is negated, and `none` price with an established breach leaves fine permission undetermined. Art. 66 supervision is explicitly not treated as an independent sanction ground.

Prices and proposed fines are nonnegative integer fen; zero bases test boundaries only. The model does not decide ledger content/retention, the substantive classification of illegally sourced timber, all penalty provisions in Arts. 70–81, or other companion norms; Art. 70(2) uses Art. 78 only as the modelled example of a specific penalty ground. Both candidates (an in-statute linkage gap and companion-norm supplementation) remain unverified and outside the current rule set; the latter rests on the unverified external premise that a companion norm actually provides a penalty. The clue that an Art. 65 first-sentence ledger breach lacks a direct enforceable consequence within this Law (`131b2ed7fa42`) **awaits legal review** and is not classified as `legislativeDefect`/`interpretiveGap`/`constructiveLeave`.
