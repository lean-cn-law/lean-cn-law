## Intangible Cultural Heritage Law Art. 2: Definition and Interface with the Cultural Relics Protection Law

Article 2 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) sets out in paragraphs the definition and enumerated categories of intangible cultural heritage and the interface for component objects and places that are cultural relics.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2(1) (definition and categories) | Passed down through generations ∧ regarded as part of cultural heritage ∧ traditional expression or related object/place ∧ within items (1)–(6) → definition holds. | `art2_intangible_heritage_definition_iff`, `art2_intangible_heritage_definition_negated_iff`, `art2_intangible_heritage_definition_edges` |
| Art. 2(2) (Cultural Relics Protection Law interface) | Object or place component of intangible heritage ∧ belongs to cultural relics ∧ Cultural Relics Protection Law applies → paragraph 2 holds. | `art2_cultural_relics_law_iff`, `art2_cultural_relics_law_negated_iff`, `art2_cultural_relics_law_edges` |

**Not included.** Specific findings on generational transmission, heritage component, expression or carrier, enumerated categories and cultural relic status are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately; the paragraph 1 quotation includes the full list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Definition.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-definition.json`](../../../../data/semantic_coverage/intangible-heritage-definition.json).
