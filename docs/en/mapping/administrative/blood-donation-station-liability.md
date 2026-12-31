## Blood Donation Law Art. 21: Liability of Blood Stations Supplying Non-Compliant Blood

Article 21 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides for an order to correct, rectification and disciplinary sanctions in serious cases, and criminal liability where a crime is constituted, when a blood station violates the Law by supplying blood not meeting State standards to medical institutions.

Module `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`, namespace `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21 general liability (order to correct) | Violation by blood station ∧ supplies non-compliant blood to medical institutions ∧ county-level or above health department orders correction → general liability holds. | `art21_correction_order_iff`, `art21_correction_order_negated_iff`, `art21_correction_order_edges` |
| Art. 21 serious consequences (rectification and sanctions) | The above supply ∧ serious circumstances causing transmission or serious risk ∧ rectification within a period ∧ disciplinary sanctions on directly responsible persons → serious-case liability holds. | `art21_serious_consequences_iff`, `art21_serious_consequences_negated_iff`, `art21_serious_consequences_edges` |
| Art. 21 criminal liability | The above supply ∧ serious circumstances ∧ constitutes a crime ∧ criminal liability pursued → criminal liability holds. | `art21_criminal_liability_iff`, `art21_criminal_liability_negated_iff`, `art21_criminal_liability_edges` |

**Not included.** Specific findings on the violation, blood standards, seriousness, transmission risk, disciplinary sanctions and criminal liability are left to external facts or authoritative interpretation.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 21. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-station-liability.json`](../../../../data/semantic_coverage/blood-donation-station-liability.json).
