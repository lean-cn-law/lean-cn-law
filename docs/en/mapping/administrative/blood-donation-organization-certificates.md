## Blood Donation Law Art. 6: Mobilisation, Military Measures and Certificates

Article 6 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) sets out in three paragraphs the mobilisation duties of listed organisations, the authority to formulate measures for active-duty servicemen, and the issuance of free blood donation certificates and subsidies.

Module `CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`, namespace `CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6(1) (mobilisation of age-eligible citizens) | Listed organisation or committee ∧ mobilises and organises age-eligible citizens of the unit or residential area → paragraph 1 holds. | `art6_organization_mobilization_iff`, `art6_organization_mobilization_negated_iff`, `art6_organization_mobilization_edges` |
| Art. 6(2) (military donation measures) | PLA health authority formulates mobilisation measures for active-duty servicemen → paragraph 2 holds. | `art6_military_donation_measures_iff`, `art6_military_donation_measures_negated_iff`, `art6_military_donation_measures_edges` |
| Art. 6(3) (certificate and subsidy) | Issues free blood donation certificate made by State Council health department ∧ relevant unit may give appropriate subsidy → paragraph 3 holds. | `art6_donor_certificate_iff`, `art6_donor_certificate_negated_iff`, `art6_donor_certificate_edges` |

**Not included.** Specific findings on organisation categories, age-eligible citizens, military measures, certificates and subsidies are left to external facts or authoritative interpretation; "may give appropriate subsidy" is discretionary, marked by the input fact.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/OrganizationAndCertificates.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-organization-certificates.json`](../../../../data/semantic_coverage/blood-donation-organization-certificates.json).
