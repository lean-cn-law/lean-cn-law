## Patent Law Art. 4: Secret Applications Involving National Security or Major Interests

Article 4 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that where an invention-creation for which a patent is applied relates to national security or major interests and requires secrecy, it shall be handled according to relevant State provisions.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4 | Where invention-creation relates to national security or major interests and requires secrecy, it must be handled according to relevant State provisions; an unestablished scenario is treated as not triggered. | `art4_iff`, `art4_negated_iff`, `art4_edges` |

**Not included.** Specific findings on national security, major interests, secrecy needs and "relevant State provisions" are left to external facts or authoritative interpretation.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentSecrecy.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/patent-secrecy.json`](../../../../data/semantic_coverage/patent-secrecy.json).
