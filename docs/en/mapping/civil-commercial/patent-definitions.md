## Patent Law Art. 2: Definitions of Invention-Creation, Invention, Utility Model and Design

Article 2 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) defines invention-creation as invention, utility model and design, and defines each of invention, utility model and design.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`. It does not duplicate existing `Patent*` modules. Modelled as four models corresponding to the four paragraphs.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2 (scope) | Invention is invention-creation ∧ utility model is invention-creation ∧ design is invention-creation → scope requirement holds. | `art2_scope_iff`, `art2_scope_negated_iff`, `art2_scope_edges` |
| Art. 2 (invention) | Directed to product, process or improvement ∧ proposes a new technical solution → invention definition holds. | `art2_invention_iff`, `art2_invention_negated_iff`, `art2_invention_edges` |
| Art. 2 (utility model) | Directed to product shape, structure or combination ∧ proposes a practical new technical solution → utility model definition holds. | `art2_utility_model_iff`, `art2_utility_model_negated_iff`, `art2_utility_model_edges` |
| Art. 2 (design) | Concerns overall/partial product shape, pattern, combination or colour combination ∧ aesthetically pleasing ∧ industrially applicable new design → design definition holds. | `art2_design_iff`, `art2_design_negated_iff`, `art2_design_edges` |

**Not included.** Specific judgments on "new technical solution", "practical" and "aesthetically pleasing and industrially applicable" are left to external facts or authoritative interpretation; this module makes no patentability conclusion on specific applications.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDefinitions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/patent-definitions.json`](../../../../data/semantic_coverage/patent-definitions.json).
