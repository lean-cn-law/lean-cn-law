## Maritime Traffic Safety Law Art. 74: distress response and ship abandonment duties

The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01), Article 74: vessels and offshore facilities in distress and their owners, operators or managers shall take effective measures to prevent or reduce loss of life and property and marine environmental pollution; when a vessel is in distress, passengers shall obey the captain's command and cooperate with emergency measures, and passengers have the right to know necessary distress information; when the captain decides to abandon ship, the captain shall organize passengers and crew to leave in order, rescue statutory navigation documents with best efforts, and leave the ship last.

Module `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`, namespace `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`. Distinct from the existing `MaritimeTraffic` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 74(1) | Distress ∧ owner/operator/manager ∧ takes effective measures to prevent/reduce loss and pollution → Article 74(1) satisfied. | `art74_owner_prevent_loss_iff`, `art74_owner_prevent_loss_negated_iff`, `art74_owner_prevent_loss_edges` |
| Article 74(2) | Vessel in distress ∧ passengers obey and cooperate ∧ right to know necessary distress information → Article 74(2) satisfied. | `art74_passenger_cooperation_iff`, `art74_passenger_cooperation_negated_iff`, `art74_passenger_cooperation_edges` |
| Article 74(3) | Captain decides to abandon ship ∧ organizes passengers/crew in order ∧ rescues statutory documents ∧ leaves last → Article 74(3) satisfied. | `art74_captain_abandon_ship_iff`, `art74_captain_abandon_ship_negated_iff`, `art74_captain_abandon_ship_edges` |

**Outside this module.** The assessment of distress, duty-bearers, effective measures, passenger cooperation and right to know, abandonment organization and captain leaving last — all determined by external norms or facts.

**Scope note.** Article 74 is verified in three paragraphs, each a conjunction. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_005/articles/第074条.md`; national coverage entries are in [`data/semantic_coverage/maritime-distress-response.json`](../../../../data/semantic_coverage/maritime-distress-response.json).
