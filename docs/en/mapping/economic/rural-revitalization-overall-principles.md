## Rural Revitalization Promotion Law Art. 4: Guiding Ideology and Five Principles

Article 4 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) requires full implementation of the rural revitalization strategy to uphold CPC leadership, apply the new development philosophy of innovation, coordination, green, openness and sharing, follow the socialist rural revitalization path with Chinese characteristics, and promote common prosperity, while observing five principles: priority development of agriculture and rural areas; the principal status of farmers; harmonious coexistence between humans and nature; reform and innovation; and context-specific, planning-first and gradual progress.

Module `CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4 (guiding ideology) | CPC leadership ∧ new development philosophy ∧ socialist rural revitalization path ∧ common prosperity all hold → Art. 4 guiding ideology holds. | `art4_preamble_iff`, `art4_preamble_negated_iff`, `art4_preamble_edges` |
| Art. 4 (five principles) | All five principles hold → Art. 4 principles hold; any negated principle yields negation. | `art4_principles_iff`, `art4_principles_negated_iff`, `art4_principles_edges` |

**Not included.** Determining the four guiding-ideology elements and the five principles is left to external facts or authoritative interpretation; specific requirements such as "priority consideration, priority satisfaction, priority guarantee and priority arrangement" are not separately modelled.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/OverallPrinciples.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-overall-principles.json`](../../../../data/semantic_coverage/rural-revitalization-overall-principles.json).
