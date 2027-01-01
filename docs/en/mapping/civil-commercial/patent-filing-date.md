## Patent Law Art. 28: Determination of the Filing Date

Article 28 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that the date on which the State Council patent administration department receives the patent application documents is the filing date; if the application documents are mailed, the postmark date of dispatch is the filing date.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 | Date of receipt by the department is the filing date ∧ mailed applications use the postmark date of dispatch → Art. 28 filing-date rule holds. | `art28_iff`, `art28_negated_iff`, `art28_edges` |

**Not included.** Specific findings on receipt date, mailing, postmark date and handling of illegible postmarks are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFilingDate.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/patent-filing-date.json`](../../../../data/semantic_coverage/patent-filing-date.json).
