## Maritime Traffic Safety Law Art. 77: compliance with rescue instructions and measures when cooperation is refused

The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01), Article 77: distressed vessels, offshore facilities, aircraft or persons in distress shall obey the instructions of the maritime search and rescue center and the on-scene commander, and timely accept rescue; where a distressed vessel, offshore facility or aircraft fails to cooperate with rescue, the on-scene commander may take corresponding rescue measures according to the critical distress situation.

Module `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`, namespace `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`. Distinct from the existing `MaritimeTraffic` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 77(1) | Distressed object ∧ obeying search/rescue center and on-scene commander instructions ∧ timely accepts rescue → Article 77(1) satisfied. | `art77_rescue_compliance_iff`, `art77_rescue_compliance_negated_iff`, `art77_rescue_compliance_edges` |
| Article 77(2) | Distressed object fails to cooperate ∧ on-scene commander ∧ critical distress situation ∧ takes corresponding rescue measures → Article 77(2) satisfied. | `art77_non_cooperative_rescue_iff`, `art77_non_cooperative_rescue_negated_iff`, `art77_non_cooperative_rescue_edges` |

**Outside this module.** The assessment of distressed objects, instruction compliance, timely acceptance of rescue, non-cooperation and on-scene commander rescue measures — all determined by external norms or facts.

**Scope note.** Article 77 is verified in two paragraphs, each a conjunction; the discretionary nature of “may take” is noted as a model input. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_005/articles/第077条.md`; national coverage entries are in [`data/semantic_coverage/maritime-rescue-compliance.json`](../../../../data/semantic_coverage/maritime-rescue-compliance.json).
