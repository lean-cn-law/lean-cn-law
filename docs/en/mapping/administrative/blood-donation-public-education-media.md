## Blood Donation Law Art. 5: Public Education and Media Public-Interest Publicity

Article 5 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides in two paragraphs for governments' public education duties and the news media's public-interest publicity duty.

Module `CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`, namespace `CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 5(1) (government public education) | Governments at all levels take measures ∧ widely publicise the significance of blood donation ∧ popularise scientific knowledge ∧ educate on preventing bloodborne diseases → paragraph 1 holds. | `art5_public_education_iff`, `art5_public_education_negated_iff`, `art5_public_education_edges` |
| Art. 5(2) (media public-interest publicity) | News media ∧ conducts public-interest blood donation publicity → paragraph 2 holds. | `art5_media_publicity_iff`, `art5_media_publicity_negated_iff`, `art5_media_publicity_edges` |

**Not included.** Specific findings on government measures, publicity and education content and media publicity are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/PublicEducationAndMedia.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; 20/20 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第005条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-public-education-media.json`](../../../../data/semantic_coverage/blood-donation-public-education-media.json).
