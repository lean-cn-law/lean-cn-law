## Sports Law Art. 48: sports level, coach title and referee technical rank systems

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 48: the State implements systems of sports level ranks, coach professional title ranks, and referee technical ranks.

Module `CnLaw.Semantics.Administrative.Sports.SportsRankSystems`, namespace `CnLaw.Semantics.Administrative.Sports.SportsRankSystems`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 48 (rank systems) | Implement sports level rank system ∧ coach title rank system ∧ referee technical rank system → Article 48 satisfied. | `art48_sports_rank_systems_iff`, `art48_sports_rank_systems_negated_iff`, `art48_sports_rank_systems_edges` |

**Outside this module.** The assessment of each rank system — all determined by external norms or facts.

**Scope note.** Article 48 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsRankSystems`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsRankSystems.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第048条.md`; national coverage entries are in [`data/semantic_coverage/sports-rank-systems.json`](../../../../data/semantic_coverage/sports-rank-systems.json).
