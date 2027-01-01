## Import and Export Commodity Inspection Law Art. 33: Prohibited Conduct, Administrative Fine and Criminal Liability

Article 33 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that importing/exporting adulterated, fake, inferior or nonconforming-passed-off-as-conforming commodities leads to orders to stop, confiscation of illegal gains and a fine of 50% to 300% of goods value; criminal liability follows if a crime is constituted.

Module `CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 33 (four prohibited conducts) | Any of adulteration, fake, inferior or nonconforming-passed-off → prohibited conduct holds. | `art33_prohibited_conduct_iff`, `art33_prohibited_conduct_negated_iff`, `art33_prohibited_conduct_edges` |
| Art. 33 (administrative liability and fine range) | Not prohibited conduct ∨ ordered to stop ∧ confiscation ∧ fine 50%–300% of goods value → administrative liability holds. | `art33_penalties_and_fine_range_iff`, `art33_penalties_and_fine_range_negated_iff`, `art33_penalties_and_fine_range_edges` |
| Art. 33 (criminal liability) | No crime ∨ criminal liability pursued when crime constituted → criminal liability holds. | `art33_criminal_liability_iff`, `art33_criminal_liability_negated_iff`, `art33_criminal_liability_edges` |

**Not included.** Specific findings on conducts, orders, confiscation, goods/fine amounts and crime elements are left to external facts or authoritative interpretation.

**Numeric modelling.** Goods value and fine amount are in integer fen; the fine range is checked by exact `Nat` condition `goods*50 ≤ fine*100 ∧ fine ≤ goods*3` (inclusive), with boundary tests at 50% and 300%.

**Usage note.** Art. 33 is modeled by conduct, administrative liability and criminal liability. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ProhibitedConductPenalties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第033条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-prohibited-conduct-penalties.json`](../../../../data/semantic_coverage/import-export-inspection-prohibited-conduct-penalties.json).
