## Patent Law Art. 39: Grant Decision, Registration and Announcement, and Effect for Invention Patent Applications

Article 39 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that where substantive examination of an invention patent application finds no ground for rejection, the State Council patent administration department decides to grant the invention patent right, issues the invention patent certificate, registers and announces it, and the invention patent right takes effect from the announcement date.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 39 | Where substantive examination finds no rejection grounds, grant decision ∧ certificate ∧ registration/announcement ∧ effective from announcement date are required; an unestablished condition is not triggered. | `art39_iff`, `art39_negated_iff`, `art39_edges` |

**Not included.** Specific findings on substantive examination results, decision, certificate, registration/announcement and effective date are left to external facts or authoritative interpretation.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantInvention.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第039条.md`; national coverage registration is in [`data/semantic_coverage/patent-grant-invention.json`](../../../../data/semantic_coverage/patent-grant-invention.json).
