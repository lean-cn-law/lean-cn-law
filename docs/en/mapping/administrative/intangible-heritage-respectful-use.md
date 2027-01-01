## Intangible Cultural Heritage Law Art. 5: Respectful Use and Prohibition of Distortion or Derogation

Article 5 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides in two paragraphs that use of intangible cultural heritage shall respect its form and connotation, and prohibits use by distortion, derogation or similar means.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 5(1) (respectful use) | Uses intangible cultural heritage ∧ respects its form and connotation → paragraph 1 holds. | `art5_respectful_use_iff`, `art5_respectful_use_negated_iff`, `art5_respectful_use_edges` |
| Art. 5(2) (prohibition) | No use by distortion or derogation → paragraph 2 holds. | `art5_prohibited_use_iff`, `art5_prohibited_use_negated_iff`, `art5_prohibited_use_edges` |

**Not included.** Specific findings on use, respect for form and connotation, and distortion or derogation are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RespectfulUseAndProhibition.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第005条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-respectful-use.json`](../../../../data/semantic_coverage/intangible-heritage-respectful-use.json).
