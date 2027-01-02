## Intangible Cultural Heritage Law Art. 10: Commendation and Rewards

Article 10 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides for commendation and rewards, in accordance with relevant State rules, to organisations and individuals making significant contributions to intangible cultural heritage protection.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 10 (commendation and rewards) | Organisation or individual makes significant contribution ∧ commended and rewarded per State rules → Art. 10 holds. | `art10_commendation_and_rewards_iff`, `art10_commendation_and_rewards_negated_iff`, `art10_commendation_and_rewards_edges` |

**Not included.** Specific findings on significant contribution and commendation/rewards are left to external facts or authoritative interpretation.

**Usage note.** Art. 10 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/CommendationAndRewards.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第010条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-commendation-rewards.json`](../../../../data/semantic_coverage/intangible-heritage-commendation-rewards.json).
