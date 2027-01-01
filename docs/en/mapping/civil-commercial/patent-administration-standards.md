## Patent Law Art. 21: Service Standards and Confidentiality Duties of the Patent Administration Department

Article 21 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has three paragraphs covering the State Council patent administration department's objective, fair, accurate and timely handling of patent applications and requests according to law; strengthening patent information public services; and confidentiality duties before publication or announcement.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21 para. 1 | Objective ∧ fair ∧ accurate ∧ timely ∧ lawful handling of applications and requests → para. 1 holds. | `art21_paragraph1_iff`, `art21_paragraph1_negated_iff`, `art21_paragraph1_edges` |
| Art. 21 para. 2 | Public service system ∧ complete accurate timely information publication ∧ basic data ∧ regular gazette ∧ dissemination and utilization → para. 2 holds. | `art21_paragraph2_iff`, `art21_paragraph2_negated_iff`, `art21_paragraph2_edges` |
| Art. 21 para. 3 | Before publication or announcement, staff and relevant persons have confidentiality duties; after publication/announcement treated as not triggered. | `art21_paragraph3_iff`, `art21_paragraph3_negated_iff`, `art21_paragraph3_edges` |

**Not included.** Findings on performance of duties, publication/announcement, scope of staff and relevant persons, and confidential content are left to external facts or authoritative interpretation.

**Usage note.** Paragraphs 1 and 2 use strong Kleene conjunction; paragraph 3 uses the conditional norm `condition.not.or consequence`. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministrationStandards.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/patent-administration-standards.json`](../../../../data/semantic_coverage/patent-administration-standards.json).
