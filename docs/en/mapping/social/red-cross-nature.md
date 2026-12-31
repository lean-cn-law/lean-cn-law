## Red Cross Law Art. 2: Nature of the Red Cross Society of China

Article 2 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that the Red Cross Society of China is the unified Red Cross organisation of the PRC and a social relief group engaged in humanitarian work.

Module `CnLaw.Semantics.Social.RedCrossSociety.Nature`, namespace `CnLaw.Semantics.Social.RedCrossSociety.Nature`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2 (nature) | Unified Red Cross organisation of the PRC ∧ social relief group engaged in humanitarian work → Art. 2 holds. | `art2_red_cross_nature_iff`, `art2_red_cross_nature_negated_iff`, `art2_red_cross_nature_edges` |

**Not included.** Specific findings on the nature of a unified Red Cross organisation or social relief group are left to external facts or authoritative interpretation.

**Usage note.** Art. 2 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.Nature`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Nature.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-nature.json`](../../../../data/semantic_coverage/red-cross-nature.json).
