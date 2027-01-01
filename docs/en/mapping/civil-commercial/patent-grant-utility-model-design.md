## Patent Law Art. 40: Preliminary Examination Grant and Effect for Utility Model and Design Applications

Article 40 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that where preliminary examination of a utility model or design patent application finds no ground for rejection, the State Council patent administration department decides to grant the right, issues the corresponding patent certificate, registers and announces it, and the right takes effect from the announcement date.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 40 | Where preliminary examination finds no rejection grounds, grant decision ∧ corresponding certificate ∧ registration/announcement ∧ effective from announcement date are required; an unestablished condition is not triggered. | `art40_iff`, `art40_negated_iff`, `art40_edges` |

**Not included.** Specific findings on preliminary examination, grant decision, certificate, registration/announcement and effective date are left to external facts or authoritative interpretation.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantUtilityModelDesign.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第040条.md`; national coverage registration is in [`data/semantic_coverage/patent-grant-utility-model-design.json`](../../../../data/semantic_coverage/patent-grant-utility-model-design.json).
