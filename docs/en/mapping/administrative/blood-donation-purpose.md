## Blood Donation Law Art. 1: Legislative Purpose

Article 1 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides that the Law is enacted to ensure the need for and safety of clinical blood use, protect the health of donors and recipients, promote the humanitarian spirit, and advance socialist material and spiritual civilisation.

Module `CnLaw.Semantics.Administrative.BloodDonation.Purpose`, namespace `CnLaw.Semantics.Administrative.BloodDonation.Purpose`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (legislative purpose) | Ensures need and safety of clinical blood use ∧ protects health of donors and recipients ∧ promotes humanitarian spirit ∧ advances socialist material and spiritual civilisation → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Realisation and specific findings on the four purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of four purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/Purpose.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; 13/13 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-purpose.json`](../../../../data/semantic_coverage/blood-donation-purpose.json).
