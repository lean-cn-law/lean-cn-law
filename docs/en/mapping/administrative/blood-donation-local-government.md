## Blood Donation Law Art. 3: Leadership Duties of Local People's Governments

Article 3 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides that local people's governments at all levels lead blood donation work within their jurisdictions, make unified plans and organise and coordinate relevant departments to do that work together.

Module `CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`, namespace `CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 (leadership duties of local governments) | Leads blood donation work within jurisdiction ∧ makes unified planning ∧ organises and coordinates relevant departments → Art. 3 holds. | `art3_local_government_leadership_iff`, `art3_local_government_leadership_negated_iff`, `art3_local_government_leadership_edges` |

**Not included.** Specific performance and findings on leading, planning and coordination are left to external facts or authoritative interpretation.

**Usage note.** Art. 3 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LocalGovernmentLeadership.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-local-government.json`](../../../../data/semantic_coverage/blood-donation-local-government.json).
