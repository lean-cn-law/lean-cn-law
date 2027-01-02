## Intangible Cultural Heritage Law Art. 43: Measures for Local Representative Item Lists

Article 43 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that measures for establishing local representative intangible cultural heritage item lists are formulated by provinces, autonomous regions and municipalities directly under the Central Government with reference to relevant provisions of this Law.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 43 (local lists measures) | Province, autonomous region or municipality formulates measures for local representative item lists ∧ with reference to relevant provisions → Art. 43 holds. | `art43_local_representative_item_lists_iff`, `art43_local_representative_item_lists_negated_iff`, `art43_local_representative_item_lists_edges` |

**Not included.** Specific findings on the formulating body and "with reference to relevant provisions" are left to external facts or authoritative interpretation.

**Usage note.** Art. 43 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/LocalRepresentativeItemLists.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第043条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-local-lists.json`](../../../../data/semantic_coverage/intangible-heritage-local-lists.json).
