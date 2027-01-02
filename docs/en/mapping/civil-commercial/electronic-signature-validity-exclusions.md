## Electronic Signature Law Art. 3: Agreed Use of Electronic Signatures, Legal Effect and Excluded Documents

Article 3 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides that parties may agree to use or not use electronic signatures/data messages; agreed documents may not be denied legal effect solely for electronic form; and documents involving personal relations, suspension of utility services or other regulated cases are excluded.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3(1) (agreed use) | Parties may agree to use or not use electronic signature/data message → paragraph 1 holds. | `art3_agreement_to_use_iff`, `art3_agreement_to_use_negated_iff`, `art3_agreement_to_use_edges` |
| Art. 3(2) (effect not denied) | Not agreed ∨ legal effect not denied solely for electronic form → paragraph 2 holds. | `art3_effect_not_denied_iff`, `art3_effect_not_denied_negated_iff`, `art3_effect_not_denied_edges` |
| Art. 3(3) (exclusions) | Falls within one of the three excluded categories → exclusion holds. | `art3_exclusions_iff`, `art3_exclusions_negated_iff`, `art3_exclusions_edges` |

**Not included.** Specific findings on agreed use, denial of effect and the three excluded categories are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately; the paragraph 3 quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/FormalValidityAndExclusions.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-validity-exclusions.json`](../../../../data/semantic_coverage/electronic-signature-validity-exclusions.json).
