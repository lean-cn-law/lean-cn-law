## Blood Donation Law Art. 12: Hygiene Standards for Packaging, Storage and Transport of Clinical Blood

Article 12 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) requires the packaging, storage and transport of clinical blood to comply with State hygiene standards and requirements.

Module `CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`, namespace `CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 12 (hygiene standards) | Packaging ∧ storage ∧ transport all comply with State hygiene standards and requirements → Art. 12 holds. | `art12_clinical_blood_hygiene_standards_iff`, `art12_clinical_blood_hygiene_standards_negated_iff`, `art12_clinical_blood_hygiene_standards_edges` |

**Not included.** Specific findings on whether packaging, storage and transport comply with State hygiene standards are left to external facts or authoritative interpretation.

**Usage note.** Art. 12 is a conjunction of three stages. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/ClinicalBloodHygieneStandards.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第012条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-clinical-hygiene-standards.json`](../../../../data/semantic_coverage/blood-donation-clinical-hygiene-standards.json).
