## Sports Law Art. 13: commendation and rewards

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 13: the State, in accordance with relevant provisions, gives commendation and rewards to organizations and individuals that have made outstanding contributions to the development of the sports cause.

Module `CnLaw.Semantics.Administrative.Sports.CommendationAndRewards`, namespace `CnLaw.Semantics.Administrative.Sports.CommendationAndRewards`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13 (commendation and rewards) | Organization or individual ∧ outstanding contribution to sports development ∧ in accordance with relevant provisions ∧ grants commendation and rewards → Article 13 satisfied. | `art13_commendation_and_rewards_iff`, `art13_commendation_and_rewards_negated_iff`, `art13_commendation_and_rewards_edges` |

**Outside this module.** The assessment of “outstanding contribution”, “relevant provisions” and “commendation and rewards” — all determined by external norms or facts.

**Scope note.** Article 13 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.CommendationAndRewards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.CommendationAndRewards.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/sports-commendation-rewards.json`](../../../../data/semantic_coverage/sports-commendation-rewards.json).
