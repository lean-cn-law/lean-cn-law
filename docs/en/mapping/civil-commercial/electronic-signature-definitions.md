## Electronic Signature Law Art. 2: Definitions of Electronic Signature and Data Message

Article 2 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) defines electronic signature and data message.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2(1) (electronic signature) | Electronic data contained/attached in data message ∧ identifies signatory ∧ indicates recognition → definition holds. | `art2_electronic_signature_definition_iff`, `art2_electronic_signature_definition_negated_iff`, `art2_electronic_signature_definition_edges` |
| Art. 2(2) (data message) | Information generated/sent/received/stored by electronic, optical, magnetic or similar means → definition holds. | `art2_data_message_definition_iff`, `art2_data_message_definition_negated_iff`, `art2_data_message_definition_edges` |

**Not included.** Specific findings on electronic form, identity, recognition and generation means are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Definitions.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-definitions.json`](../../../../data/semantic_coverage/electronic-signature-definitions.json).
