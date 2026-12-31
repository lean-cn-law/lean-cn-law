## Maritime Traffic Safety Law Art. 72: duties to report maritime distress

The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01), Article 72: vessels, offshore facilities, aircraft and persons in distress at sea shall immediately report to the maritime search and rescue center and shall not conceal or falsely report maritime distress; those that mistakenly send distress alert signals shall, in addition to immediately reporting to the center, take necessary measures to eliminate the impact; any other unit or individual discovering or learning of maritime distress shall immediately report to the center.

Module `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`, namespace `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`. Distinct from the existing `MaritimeTraffic` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 72(1) | Distress at sea ∧ immediate report to center ∧ no concealment or false report → Article 72(1) satisfied. | `art72_distress_immediate_report_iff`, `art72_distress_immediate_report_negated_iff`, `art72_distress_immediate_report_edges` |
| Article 72(2) | Mistaken distress alert ∧ immediate report ∧ necessary measures to eliminate impact → Article 72(2) satisfied. | `art72_false_alarm_report_iff`, `art72_false_alarm_report_negated_iff`, `art72_false_alarm_report_edges` |
| Article 72(3) | Other unit/individual discovers or learns of distress ∧ immediate report to center → Article 72(3) satisfied. | `art72_other_observer_report_iff`, `art72_other_observer_report_negated_iff`, `art72_other_observer_report_edges` |

**Outside this module.** The assessment of distress, immediate reporting, concealment/false reporting, mistaken signals and elimination measures — all determined by external norms or facts.

**Scope note.** Article 72 is verified in three paragraphs, each a conjunction. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_005/articles/第072条.md`; national coverage entries are in [`data/semantic_coverage/maritime-distress-reporting.json`](../../../../data/semantic_coverage/maritime-distress-reporting.json).
