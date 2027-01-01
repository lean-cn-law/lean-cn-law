## Electronic Signature Law Art. 22: Complete and Accurate Certificate Content During Validity and Relying Party Verification

Article 22 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) requires providers to ensure certificate content is complete and accurate during the validity period and that relying parties can verify or understand the content and other relevant matters.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 22 (validity and relying party) | Ensure complete/accurate during validity ∧ ensure relying party can verify/understand → Art. 22 holds. | `art22_validity_and_relying_party_access_iff`, `art22_validity_and_relying_party_access_negated_iff`, `art22_validity_and_relying_party_access_edges` |

**Not included.** Specific findings on completeness/accuracy during validity and relying-party verification are left to external facts or authoritative interpretation.

**Usage note.** Art. 22 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ValidityAndRelyingPartyAccess.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第022条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-validity-relying-party.json`](../../../../data/semantic_coverage/electronic-signature-validity-relying-party.json).
