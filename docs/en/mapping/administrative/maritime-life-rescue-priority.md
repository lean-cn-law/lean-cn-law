## Maritime Traffic Safety Law Art. 66: right to life rescue and its priority

The Maritime Traffic Safety Law of the PRC (`cn_04_005`, revised 2021-04-29, effective 2021-09-01), Article 66: persons in distress at sea have the right to life rescue according to law; life rescue takes priority over environmental and property rescue.

Module `CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`, namespace `CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`. Distinct from the existing `MaritimeTraffic` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 66 (right to life rescue) | Persons in distress enjoy right to life rescue per law ∧ life rescue priority over environment/property rescue → Article 66 satisfied. | `art66_life_rescue_priority_iff`, `art66_life_rescue_priority_negated_iff`, `art66_life_rescue_priority_edges` |

**Outside this module.** The assessment of the right to life rescue and priority order — all determined by external norms or facts.

**Scope note.** Article 66 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_005/articles/第066条.md`; national coverage entries are in [`data/semantic_coverage/maritime-life-rescue-priority.json`](../../../../data/semantic_coverage/maritime-life-rescue-priority.json).
