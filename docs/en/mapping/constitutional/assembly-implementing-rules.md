## Assembly Law Art. 35: Formulation of Implementing Regulations and Measures

Article 35 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides in two paragraphs that the State Council public security department may formulate implementing regulations for State Council approval, and provincial people's congress standing committees may formulate implementing measures.

Module `CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`, namespace `CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 35(1) (implementing regulations) | State Council public security department formulates implementing regulations ∧ submits to State Council for approval and implementation → paragraph 1 holds. | `art35_state_council_public_security_rules_iff`, `art35_state_council_public_security_rules_negated_iff`, `art35_state_council_public_security_rules_edges` |
| Art. 35(2) (implementing measures) | Provincial people's congress standing committee formulates implementing measures → paragraph 2 holds. | `art35_provincial_measures_iff`, `art35_provincial_measures_negated_iff`, `art35_provincial_measures_edges` |

**Not included.** Specific findings on formulation and approval and provincial measures are left to external facts or authoritative interpretation; "may formulate" is discretionary and marked by input facts.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ImplementingRules.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; 8/8 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第035条.md`; national coverage registration is in [`data/semantic_coverage/assembly-implementing-rules.json`](../../../../data/semantic_coverage/assembly-implementing-rules.json).
