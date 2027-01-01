## Intangible Cultural Heritage Law Art. 1: Legislative Purpose

Article 1 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that the Law is enacted to inherit and carry forward the fine traditional culture of the Chinese nation, promote socialist spiritual civilisation, and strengthen the protection and preservation of intangible cultural heritage.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (legislative purpose) | Inherits and carries forward fine traditional culture ∧ promotes socialist spiritual civilisation ∧ strengthens protection and preservation → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Realisation and specific findings on the three purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of three purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Purpose.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-purpose.json`](../../../../data/semantic_coverage/intangible-heritage-purpose.json).
