## Blood Donation Law Art. 17: Rewards for Outstanding Blood Donation Units and Individuals

Article 17 of the PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01) provides that people's governments at all levels and Red Cross societies give rewards to units and individuals who actively participate in blood donation or achieve outstanding results in blood donation work.

Module `CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`, namespace `CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`. It does not duplicate existing `BloodDonation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17 (rewards) | Unit or individual actively donating or achieving outstanding results ∧ governments at all levels and Red Cross give rewards → Art. 17 holds. | `art17_rewards_for_donation_iff`, `art17_rewards_for_donation_negated_iff`, `art17_rewards_for_donation_edges` |

**Not included.** Specific findings on eligibility, outstanding results and rewarding bodies are left to external facts or authoritative interpretation.

**Usage note.** Art. 17 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/RewardsForDonation.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第017条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-rewards.json`](../../../../data/semantic_coverage/blood-donation-rewards.json).
