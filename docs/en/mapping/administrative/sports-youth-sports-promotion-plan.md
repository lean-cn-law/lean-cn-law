## Sports Law Art. 24: youth and school sports activity promotion plan

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 24: the State implements a youth and school sports activity promotion plan, improves the youth and school sports work system, cultivates and strengthens youth sports fitness awareness, promotes the development and popularization of youth and school sports activities, and promotes youth physical and mental health and a strong physique.

Module `CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan`, namespace `CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 24 (promotion plan) | Implement promotion plan ∧ improve work system ∧ cultivate awareness ∧ promote development and popularization ∧ promote physical and mental health → Article 24 satisfied. | `art24_youth_sports_promotion_plan_iff`, `art24_youth_sports_promotion_plan_negated_iff`, `art24_youth_sports_promotion_plan_edges` |

**Outside this module.** The assessment of requirements and youth physical and mental health — all determined by external norms or facts.

**Scope note.** Article 24 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第024条.md`; national coverage entries are in [`data/semantic_coverage/sports-youth-sports-promotion-plan.json`](../../../../data/semantic_coverage/sports-youth-sports-promotion-plan.json).
