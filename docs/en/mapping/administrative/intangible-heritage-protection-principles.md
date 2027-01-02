## Intangible Cultural Heritage Law Art. 4: Protection Principles and Orientation

Article 4 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) requires protection to emphasise authenticity, integrity and transmissibility and to benefit cultural identity, national unity and ethnic solidarity, and social harmony and sustainable development.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4 (protection principles) | Emphasises authenticity, integrity and transmissibility ∧ benefits Chinese cultural identity ∧ benefits national unity and ethnic solidarity ∧ benefits social harmony and sustainable development → Art. 4 holds. | `art4_protection_principles_iff`, `art4_protection_principles_negated_iff`, `art4_protection_principles_edges` |

**Not included.** Specific findings on the principles and orientations are left to external facts or authoritative interpretation.

**Usage note.** Art. 4 is a conjunction of four requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ProtectionPrinciples.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-protection-principles.json`](../../../../data/semantic_coverage/intangible-heritage-protection-principles.json).
