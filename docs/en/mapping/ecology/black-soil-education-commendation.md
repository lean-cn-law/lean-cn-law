## Black Soil Protection Law Art. 7: Public Education and Commendation

Article 7 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has two paragraphs: people's governments at all levels strengthen publicity and education and raise public awareness of black soil protection; units and individuals making outstanding contributions are commended and rewarded according to relevant State provisions.

Module `CnLaw.Semantics.Ecology.BlackSoil.EducationAndCommendation`, namespace `CnLaw.Semantics.BlackSoil.EducationAndCommendation`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 para. 1 | Strengthen publicity and education ∧ raise public awareness → para. 1 holds. | `art7_paragraph1_iff`, `art7_paragraph1_negated_iff`, `art7_paragraph1_edges` |
| Art. 7 para. 2 | Where outstanding contributions are made, commendation ∧ reward according to State provisions; no outstanding contribution is not triggered. | `art7_paragraph2_iff`, `art7_paragraph2_negated_iff`, `art7_paragraph2_edges` |

**Not included.** Specific findings on publicity/education, awareness, outstanding contributions, commendation and rewards are left to external facts or authoritative interpretation.

**Usage note.** Paragraph 1 uses strong Kleene conjunction; paragraph 2 uses the conditional norm `condition.not.or consequence`. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.EducationAndCommendation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EducationAndCommendation.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-education-commendation.json`](../../../../data/semantic_coverage/black-soil-education-commendation.json).
