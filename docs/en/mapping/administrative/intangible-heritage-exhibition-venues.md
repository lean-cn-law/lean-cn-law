## Intangible Cultural Heritage Law Art. 36: Establishment and Use of Exhibition and Inheritance Venues

Article 36 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that the State encourages and supports citizens, legal persons and other organisations to lawfully establish exhibition and inheritance venues to display and transmit representative intangible cultural heritage items.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 36 (venues establishment and use) | State encourages and supports lawful establishment of exhibition and inheritance venues ∧ display and inheritance of representative items → Art. 36 holds. | `art36_exhibition_and_inheritance_venues_iff`, `art36_exhibition_and_inheritance_venues_negated_iff`, `art36_exhibition_and_inheritance_venues_edges` |

**Not included.** Specific findings on venue establishment, encouragement and support, and display/inheritance conduct are left to external facts or authoritative interpretation.

**Usage note.** Art. 36 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ExhibitionAndInheritanceVenues.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第036条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-exhibition-venues.json`](../../../../data/semantic_coverage/intangible-heritage-exhibition-venues.json).
