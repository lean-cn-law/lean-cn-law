---

## PRC Maritime Traffic Safety Law: refusal of rescue by persons in distress and object of compulsory measures

[PRC Maritime Traffic Safety Law](https://flk.npc.gov.cn/) (revised 2021-04-29, effective 2021-09-01; national skeleton `law_id` `cn_04_005`; checked 2026-12-15).
Module `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueRefusal`, theorem prefix `CnLaw.Semantics.MaritimeTraffic.RescueRefusal`. Claimed in [legal-review Issue #444](https://github.com/lean-cn-law/lean-cn-law/issues/444). The existing `PortPassage` module is left untouched; this topic adds only this module and its coverage/mapping shards.

| Provision | Scenario checked and result | Public theorems |
| --- | --- | --- |
| Art. 66 | Persons in distress at sea have a right to life rescue; the right is established when the subject is a person and in distress. | `rescueRight_iff` |
| Art. 72(1) | Distress at sea requires immediate reporting to the maritime search-and-rescue centre and prohibits concealment or false reporting; failure to report and false reporting are distinct breaches. | `art72Duty_iff`, `art72_reportBreach_iff` |
| Art. 74(2) | When a ship is in distress, passengers must obey the master and cooperate with emergency measures; non-compliance establishes breach. | `passengerObedience_iff` |
| Art. 75 | On receiving a distress signal or discovering life in danger, and without seriously endangering one's own safety, a ship, offshore facility or aircraft must do its best to rescue; failure establishes breach. | `art75Duty_iff`, `art75_breach_iff` |
| Art. 76(2), (4) | Search participants must obey on-scene command and report progress; they may not withdraw without the centre's consent. | `art76_commandBreach_iff`, `art76_withdrawal_iff` |
| Art. 77 | The para. 1 duty subjects include vessels, offshore facilities, aircraft and persons in distress; the para. 2 compulsory-measure authorization covers only vessels, offshore facilities and aircraft, and requires non-cooperation plus a critical situation. Where a person is the sole subject, authorization is negated and the linkage marker is established; where the subject is a vessel, authorization is established. | `art77_measureAuthorized_iff`, `personOnly_no_measured_authorization`, `ship_noncooperation_authorized`, `rescueExamples`, `rescueCandidates_unverified`, `rescueCandidates_disagree` |

Synthetic regressions hold other facts fixed while varying subject category, non-cooperation, criticality and reporting/rescue performance: with a person as sole distressed subject, non-cooperating and critical, para. 2 authorization is negated and `personOnlyRemedyGap` is established; changing the same subject to a distressed vessel makes authorization established; negating non-cooperation or criticality changes the result accordingly.

All elements use three-valued `FactStatus`; subject category, distress, obedience/cooperation and criticality are external facts, and flag state is not substituted for category. The model does not decide the type or intensity of "corresponding rescue measures", the lawful limits of coercive measures against persons, search costs, penalties/compensation, or other provisions and international treaties. Both candidates (a literal authorization gap for persons under para. 2 vs. a purposive reading permitting necessary measures against non-cooperating persons) are `unverified` and outside the current rule set. The clue that Art. 77(2) does not expressly authorize compulsory rescue when a person in distress refuses rescue (`e66aad885630`) **awaits legal review** and is not classified as `legislativeDefect`/`interpretiveGap`/`constructiveLeave`.
