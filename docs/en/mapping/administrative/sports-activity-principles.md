## Sports Law Art. 9: principles for conducting and participating in sports activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 9: conducting and participating in sports activities shall follow the principles of lawfulness and compliance, honesty and good faith, respect for science, adaptation to local conditions, diligence and thrift, and ensuring safety.

Module `CnLaw.Semantics.Administrative.Sports.ActivityPrinciples`, namespace `CnLaw.Semantics.Administrative.Sports.ActivityPrinciples`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 9 (activity principles) | Conduct/participate in sports activities ∧ lawfulness ∧ honesty ∧ respect for science ∧ local adaptation ∧ diligence and thrift ∧ safety → Article 9 satisfied. | `art9_activity_principles_iff`, `art9_activity_principles_negated_iff`, `art9_activity_principles_edges` |

**Outside this module.** The assessment of conducting/participating in sports activities and the six principles — all determined by external norms or facts.

**Scope note.** Article 9 is a seven-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ActivityPrinciples`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ActivityPrinciples.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第009条.md`; national coverage entries are in [`data/semantic_coverage/sports-activity-principles.json`](../../../../data/semantic_coverage/sports-activity-principles.json).
