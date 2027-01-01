## Red Cross Law Art. 6: International Friendly Cooperation

Article 6 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that the Red Cross Society of China develops friendly cooperative relations with Red Cross and Red Crescent societies of all countries on the principles of independence, equality and mutual respect.

Module `CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`, namespace `CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6 (international cooperation) | Follows independence, equality and mutual respect ∧ develops friendly cooperation with national Red Cross and Red Crescent societies → Art. 6 holds. | `art6_international_relations_iff`, `art6_international_relations_negated_iff`, `art6_international_relations_edges` |

**Not included.** Specific findings on the principles and development of friendly cooperation are left to external facts or authoritative interpretation.

**Usage note.** Art. 6 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/InternationalRelations.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-international-relations.json`](../../../../data/semantic_coverage/red-cross-international-relations.json).
