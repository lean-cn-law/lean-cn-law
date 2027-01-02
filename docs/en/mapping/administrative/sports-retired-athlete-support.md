## Sports Law Art. 47: vocational training, social security, employment and entrepreneurship services for retired athletes

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 47: people's governments at all levels shall strengthen vocational skills training and social security for retired athletes, and provide guidance and services for their employment and entrepreneurship.

Module `CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport`, namespace `CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 47 (retired athlete support) | Governments strengthen vocational training and social security ∧ provide guidance and services for employment and entrepreneurship → Article 47 satisfied. | `art47_retired_athlete_support_iff`, `art47_retired_athlete_support_negated_iff`, `art47_retired_athlete_support_edges` |

**Outside this module.** The assessment of vocational training, social security and employment/entrepreneurship guidance — all determined by external norms or facts.

**Scope note.** Article 47 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第047条.md`; national coverage entries are in [`data/semantic_coverage/sports-retired-athlete-support.json`](../../../../data/semantic_coverage/sports-retired-athlete-support.json).
