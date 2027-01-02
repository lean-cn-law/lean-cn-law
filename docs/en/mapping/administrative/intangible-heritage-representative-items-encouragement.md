## Intangible Cultural Heritage Law Art. 28: Encouraging Inheritance and Dissemination of Representative Items

Article 28 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that the State encourages and supports inheritance and dissemination of representative intangible cultural heritage items.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 (inheritance and dissemination) | State encourages and supports inheritance and dissemination of representative items → Art. 28 holds. | `art28_representative_items_encouragement_iff`, `art28_representative_items_encouragement_negated_iff`, `art28_representative_items_encouragement_edges` |

**Not included.** Specific findings on measures and inheritance/dissemination of representative items are left to external facts or authoritative interpretation.

**Usage note.** Art. 28 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RepresentativeItemsEncouragement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-representative-items-encouragement.json`](../../../../data/semantic_coverage/intangible-heritage-representative-items-encouragement.json).
