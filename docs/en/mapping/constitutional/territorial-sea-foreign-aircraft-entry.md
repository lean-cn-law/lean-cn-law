## Territorial Sea and Contiguous Zone Law Art. 12: entry of foreign aircraft into airspace above territorial sea

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 12: foreign aircraft may enter the airspace above the PRC's territorial sea only pursuant to an agreement or protocol concluded between that state's government and the PRC Government, or with the approval or acceptance of the PRC Government or its authorized organs.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 12 (aircraft entry) | Foreign aircraft enters PRC territorial sea airspace ∧ (intergovernmental agreement ∨ approval/acceptance by PRC Government or authorized organ) → Article 12 satisfied. | `art12_foreign_aircraft_entry_iff`, `art12_foreign_aircraft_entry_negated_iff`, `art12_foreign_aircraft_entry_edges` |

**Outside this module.** The assessment of agreements, approval and entry — all determined by external norms or facts.

**Scope note.** Article 12 is the conjunction of the entry fact and the condition “agreement ∨ approval/acceptance”. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第012条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-foreign-aircraft-entry.json`](../../../../data/semantic_coverage/territorial-sea-foreign-aircraft-entry.json).
