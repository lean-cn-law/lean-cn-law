## Patent Law Art. 56: Cross Compulsory Licences for Dependent Patents

Article 56 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has two paragraphs: where a later patent represents a major technological advance of significant economic significance over an earlier patent and its implementation depends on the earlier patent, the State Council patent administration department may, upon application by the later patentee, grant a compulsory licence to implement the earlier patent; where such a licence has been granted, it may, upon application by the earlier patentee, also grant a compulsory licence to implement the later patent.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`. It does not duplicate existing `PatentCompulsoryLicense` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 56 para. 1 | Later patent represents major technological progress of significant economic significance ∧ implementation depends on earlier patent ∧ later patentee applies → may grant compulsory licence to implement earlier patent; unestablished preconditions not triggered. | `art56_paragraph1_iff`, `art56_paragraph1_negated_iff`, `art56_paragraph1_edges` |
| Art. 56 para. 2 | Licence to implement earlier patent already granted under preceding paragraph ∧ earlier patentee applies → may grant compulsory licence to implement later patent; unestablished preconditions not triggered. | `art56_paragraph2_iff`, `art56_paragraph2_negated_iff`, `art56_paragraph2_edges` |

**Not included.** Specific findings on significant economic major technological progress, implementation dependence, applications and licensing acts are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDependentCompulsoryLicense.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第056条.md`; national coverage registration is in [`data/semantic_coverage/patent-dependent-compulsory-license.json`](../../../../data/semantic_coverage/patent-dependent-compulsory-license.json).
