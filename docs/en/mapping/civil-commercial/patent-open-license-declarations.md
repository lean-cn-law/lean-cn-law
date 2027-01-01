## Patent Law Art. 50: Open License Declarations and Withdrawals

Article 50 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has two paragraphs covering open license declarations and announcements, patent evaluation reports for utility model/design patents, and withdrawal of open license declarations and effect on prior licenses.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`. It does not duplicate existing `PatentOpenLicense` (term/announcement date computation) and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 50 para. 1 (first part) | Where the patentee declares in writing willingness to license and specifies fee payment method and standard, the patent administration department announces and implements an open license; no declaration is not triggered. | `art50_paragraph1_license_iff`, `art50_paragraph1_license_negated_iff`, `art50_paragraph1_license_edges` |
| Art. 50 para. 1 (second part) | Where an open license declaration is filed for a utility model or design, a patent evaluation report is required; no declaration is not triggered. | `art50_paragraph1_evaluation_report_iff`, `art50_paragraph1_evaluation_report_negated_iff`, `art50_paragraph1_evaluation_report_edges` |
| Art. 50 para. 2 | Withdrawing an open license declaration requires written submission, department announcement, and non-interference with prior open licenses; no withdrawal is not triggered. | `art50_paragraph2_iff`, `art50_paragraph2_negated_iff`, `art50_paragraph2_edges` |

**Not included.** Specific findings on written declaration, fee payment method/standard, announcement and evaluation reports are left to external facts or authoritative interpretation.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseDeclarations.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第050条.md`; national coverage registration is in [`data/semantic_coverage/patent-open-license-declarations.json`](../../../../data/semantic_coverage/patent-open-license-declarations.json).
