## Intangible Cultural Heritage Law Art. 8: Publicity and Social Awareness

Article 8 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) requires county-level and above governments to strengthen publicity for intangible cultural heritage protection and raise society-wide awareness of protection.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 8 (publicity and awareness) | County-level or above government ∧ strengthens publicity ∧ raises society-wide awareness → Art. 8 holds. | `art8_publicity_and_awareness_iff`, `art8_publicity_and_awareness_negated_iff`, `art8_publicity_and_awareness_edges` |

**Not included.** Specific findings on government level, publicity and society-wide awareness are left to external facts or authoritative interpretation.

**Usage note.** Art. 8 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PublicityAndAwareness.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第008条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-publicity-awareness.json`](../../../../data/semantic_coverage/intangible-heritage-publicity-awareness.json).
