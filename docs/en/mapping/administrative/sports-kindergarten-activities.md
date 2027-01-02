## Sports Law Art. 34: kindergarten sports activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 34: kindergartens shall provide preschool children with suitable indoor and outdoor activity venues and sports facilities and equipment, and carry out sports activities suited to the characteristics of preschool children.

Module `CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities`, namespace `CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 34 (kindergarten sports activities) | Provide suitable indoor/outdoor venues and sports facilities/equipment ∧ carry out sports activities suited to preschool characteristics → Article 34 satisfied. | `art34_kindergarten_sports_activities_iff`, `art34_kindergarten_sports_activities_negated_iff`, `art34_kindergarten_sports_activities_edges` |

**Outside this module.** The assessment of suitability and whether activities suit preschool characteristics — all determined by external norms or facts.

**Scope note.** Article 34 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第034条.md`; national coverage entries are in [`data/semantic_coverage/sports-kindergarten-activities.json`](../../../../data/semantic_coverage/sports-kindergarten-activities.json).
