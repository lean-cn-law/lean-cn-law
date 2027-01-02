## Sports Law Art. 33: student sports accident injury insurance and safety risk prevention

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 33: the State establishes and improves the accident injury insurance mechanism for student sports activities; education administrative departments and schools shall ensure safety management and injury risk prevention for school sports activities.

Module `CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`, namespace `CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 33 (accident injury insurance and safety risk prevention) | State establishes injury insurance mechanism ∧ departments and schools ensure safety management and risk prevention → Article 33 satisfied. | `art33_sports_injury_insurance_iff`, `art33_sports_injury_insurance_negated_iff`, `art33_sports_injury_insurance_edges` |

**Outside this module.** The assessment of the accident injury insurance mechanism, safety management and risk prevention — all determined by external norms or facts.

**Scope note.** Article 33 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第033条.md`; national coverage entries are in [`data/semantic_coverage/sports-injury-insurance.json`](../../../../data/semantic_coverage/sports-injury-insurance.json).
