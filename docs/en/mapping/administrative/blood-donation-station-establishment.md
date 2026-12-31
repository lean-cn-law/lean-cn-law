## Blood Donation Law Art. 8: Blood Station Nature, Establishment Approval and Conditions

Article 8 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) sets out the nature and functions of blood stations, approval for establishment, conditions for donors, and the formulation of establishment conditions and management measures.

Module `CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`, namespace `CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 8 first sentence (nature) | Institution collecting and providing clinical blood use ∧ non-profit public welfare organisation → first sentence holds. | `art8_blood_station_nature_iff`, `art8_blood_station_nature_negated_iff`, `art8_blood_station_nature_edges` |
| Art. 8 second sentence (approval) | Establishes blood station to collect blood from citizens ∧ approved by State Council health department or provincial health department → second sentence holds. | `art8_blood_station_approval_iff`, `art8_blood_station_approval_negated_iff`, `art8_blood_station_approval_edges` |
| Art. 8 third sentence (donor conditions) | Provides safe, hygienic and convenient conditions for donors → third sentence holds. | `art8_donor_conditions_iff`, `art8_donor_conditions_negated_iff`, `art8_donor_conditions_edges` |
| Art. 8 fourth sentence (establishment conditions and measures) | State Council health department formulates station establishment conditions and management measures → fourth sentence holds. | `art8_station_measures_iff`, `art8_station_measures_negated_iff`, `art8_station_measures_edges` |

**Not included.** Specific findings on station functions, non-profit nature, establishment and collection, approving authority, safe hygienic convenient conditions and formulation by the State Council health department are left to external facts or authoritative interpretation.

**Usage note.** The sentences are modeled separately and share the complete quotation of Art. 8. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationEstablishmentAndConditions.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第008条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-station-establishment.json`](../../../../data/semantic_coverage/blood-donation-station-establishment.json).
