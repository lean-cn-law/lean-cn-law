## Electronic Signature Law Art. 32: Criminal and Civil Liability for Forging, Impersonating or Misappropriating Others' Electronic Signatures

Article 32 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides for criminal liability where forging, impersonating or misappropriating others' electronic signatures constitutes a crime, and civil liability where loss is caused to others.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 32 (three conducts) | Any of forging, impersonating, misappropriating others' electronic signatures → conduct holds. | `art32_unauthorized_use_iff`, `art32_unauthorized_use_negated_iff`, `art32_unauthorized_use_edges` |
| Art. 32 (criminal liability) | No crime ∨ criminal liability pursued when crime constituted → requirement holds. | `art32_criminal_liability_iff`, `art32_criminal_liability_negated_iff`, `art32_criminal_liability_edges` |
| Art. 32 (civil liability) | No loss caused ∨ civil liability borne per law → requirement holds. | `art32_civil_liability_iff`, `art32_civil_liability_negated_iff`, `art32_civil_liability_edges` |

**Not included.** Specific findings on the three conducts, crime elements, loss and civil liability are left to external facts or authoritative interpretation.

**Usage note.** Modeled by conduct, criminal liability and civil liability. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/UnauthorizedSignatureUse.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第032条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-unauthorized-use.json`](../../../../data/semantic_coverage/electronic-signature-unauthorized-use.json).
