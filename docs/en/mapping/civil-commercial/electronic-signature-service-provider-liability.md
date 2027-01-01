## Electronic Signature Law Art. 31: Correction Order, License Revocation, Ten-Year Ban and Announcement for Provider Violations

Article 31 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides for orders to correct violations (non-compliance with rules, failure to properly preserve information or other illegal acts), revocation for failure to correct, a ten-year ban on directly responsible personnel, and announcement/notification to the industry and commerce department.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 31 (three violations) | Any of non-compliance, failure to preserve information, other illegal acts → violation holds. | `art31_violation_iff`, `art31_violation_negated_iff`, `art31_violation_edges` |
| Art. 32 (correction order) | No violation ∨ State Council department orders correction → requirement holds. | `art31_corrective_order_iff`, `art31_corrective_order_negated_iff`, `art31_corrective_order_edges` |
| Art. 31 (license revocation) | Not failing to correct ∨ license revoked → requirement holds. | `art31_license_revocation_iff`, `art31_license_revocation_negated_iff`, `art31_license_revocation_edges` |
| Art. 31 (ten-year ban) | Not revoked ∨ ban years ≥ 10 after revocation → requirement holds. | `art31_ten_year_ban_iff`, `art31_ten_year_ban_negated_iff`, `art31_ten_year_ban_edges` |
| Art. 31 (announcement) | Not revoked ∨ announced and notified to industry/commerce department → requirement holds. | `art31_announcement_iff`, `art31_announcement_negated_iff`, `art31_announcement_edges` |

**Not included.** Specific findings on violations, order, revocation, personnel and announcement/notification are left to external facts or authoritative interpretation.

**Numeric modelling.** The ten-year ban is modeled by exact `Nat` years `prohibitionYearsForResponsiblePersonnel ≥ 10` (year 10 included).

**Usage note.** Modeled as separate conditionals. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第031条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-service-provider-liability.json`](../../../../data/semantic_coverage/electronic-signature-service-provider-liability.json).
