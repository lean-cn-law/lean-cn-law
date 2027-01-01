## Red Cross Law Art. 29: Definitions of Fundamental Principles, Geneva Conventions and Additional Protocols

Article 29 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) defines in three paragraphs the fundamental principles of the International Red Cross and Red Crescent Movement, the Geneva Conventions, and their Additional Protocols.

Module `CnLaw.Semantics.Social.RedCrossSociety.Definitions`, namespace `CnLaw.Semantics.Social.RedCrossSociety.Definitions`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29(1) (fundamental principles) | Refers to the 1986 movement Charter adopted at the 25th Geneva International Red Cross Conference ∧ establishes the seven principles of humanity, impartiality, neutrality, independence, voluntary service, unity and universality → paragraph 1 holds. | `art29_fundamental_principles_iff`, `art29_fundamental_principles_negated_iff`, `art29_fundamental_principles_edges` |
| Art. 29(2) (Geneva Conventions) | Refers to the four 1949-08-12 Geneva Conventions ratified by China ∧ the four listed conventions → paragraph 2 holds. | `art29_geneva_conventions_iff`, `art29_geneva_conventions_negated_iff`, `art29_geneva_conventions_edges` |
| Art. 29(3) (Additional Protocols) | Refers to the 1977-06-08 Additional Protocols acceded to by China ∧ the two listed protocols on international and non-international armed conflict → paragraph 3 holds. | `art29_additional_protocols_iff`, `art29_additional_protocols_negated_iff`, `art29_additional_protocols_edges` |

**Not included.** Specific findings on the conference documents, the four conventions and the two protocols are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.Definitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Definitions.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-definitions.json`](../../../../data/semantic_coverage/red-cross-definitions.json).
