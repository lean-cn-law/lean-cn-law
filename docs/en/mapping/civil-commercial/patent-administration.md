## Patent Law Art. 3: Patent Administration Responsibilities

Article 3 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has two paragraphs: the patent administration department under the State Council manages national patent work, uniformly accepts and examines patent applications, and grants patent rights according to law; provincial-level patent management departments manage patent work within their administrative regions.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 para. 1 | Manages national patent work ∧ uniformly accepts and examines applications ∧ grants patent rights according to law → para. 1 holds. | `art3_state_council_department_iff`, `art3_state_council_department_negated_iff`, `art3_state_council_department_edges` |
| Art. 3 para. 2 | Provincial patent management departments responsible for patent management ∧ responsibility within their administrative region → para. 2 holds. | `art3_local_departments_iff`, `art3_local_departments_negated_iff`, `art3_local_departments_edges` |

**Not included.** Exercise of departmental duties, acceptance/examination and grant acts, and the extent of administrative regions are left to external facts or authoritative interpretation; department types are not separately gated.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministration.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/patent-administration.json`](../../../../data/semantic_coverage/patent-administration.json).
