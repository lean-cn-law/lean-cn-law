## Blood Donation Law Art. 23: Liability of Health Department Staff for Dereliction of Duty

Article 23 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides that health administrative departments and their staff who derelict their duties in supervising blood donation and use and cause serious consequences are pursued for criminal liability where a crime is constituted, and given administrative sanctions where no crime is constituted.

Module `CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`, namespace `CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23 criminal liability | Health department or staff ∧ dereliction of duty ∧ causes serious consequences ∧ constitutes crime ∧ criminal liability pursued → criminal liability holds. | `art23_dereliction_criminal_iff`, `art23_dereliction_criminal_negated_iff`, `art23_dereliction_criminal_edges` |
| Art. 23 administrative sanction | Health department or staff ∧ dereliction of duty ∧ causes serious consequences ∧ no crime constituted ∧ administrative sanction given → administrative sanction holds. | `art23_dereliction_administrative_iff`, `art23_dereliction_administrative_negated_iff`, `art23_dereliction_administrative_edges` |

**Not included.** Specific findings on subject identity, dereliction, serious consequences, crime and sanctions are left to external facts or authoritative interpretation.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 23. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionDerelictionLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-supervision-dereliction.json`](../../../../data/semantic_coverage/blood-donation-supervision-dereliction.json).
