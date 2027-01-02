## Electronic Signature Law Art. 33: Administrative Sanction and Criminal Liability for Supervising Personnel Failing to Perform Duties According to Law

Article 33 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides for administrative sanctions where staff of the supervising department fail to perform administrative licensing or supervision duties according to law, and criminal liability if a crime is constituted.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 33 (administrative sanction) | Performed duties ∨ sanction given when failed → requirement holds. | `art33_administrative_sanction_iff`, `art33_administrative_sanction_negated_iff`, `art33_administrative_sanction_edges` |
| Art. 33 (criminal liability) | No crime ∨ criminal liability pursued when crime constituted → requirement holds. | `art33_criminal_liability_iff`, `art33_criminal_liability_negated_iff`, `art33_criminal_liability_edges` |

**Not included.** Specific findings on failure to perform duties, administrative sanctions and crime elements are left to external facts or authoritative interpretation.

**Usage note.** Modeled by administrative sanction and criminal liability. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisingPersonnelLiability.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第033条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-supervising-personnel.json`](../../../../data/semantic_coverage/electronic-signature-supervising-personnel.json).
