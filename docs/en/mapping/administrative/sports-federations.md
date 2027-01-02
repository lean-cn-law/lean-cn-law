## Sports Law Art. 62: All-China Sports Federation and local sports federations

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 62: the All-China Sports Federation and local sports federations at all levels are mass sports organizations that unite various sports organizations, sports workers and sports enthusiasts, and shall play a role in developing the sports cause.

Module `CnLaw.Semantics.Administrative.Sports.SportsFederations`, namespace `CnLaw.Semantics.Administrative.Sports.SportsFederations`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 62 (sports federations) | All-China and local sports federations are mass sports organizations ∧ play a role in developing sports → Article 62 satisfied. | `art62_sports_federations_iff`, `art62_sports_federations_negated_iff`, `art62_sports_federations_edges` |

**Outside this module.** The assessment of organizational nature and role — all determined by external norms or facts.

**Scope note.** Article 62 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsFederations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFederations.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第062条.md`; national coverage entries are in [`data/semantic_coverage/sports-federations.json`](../../../../data/semantic_coverage/sports-federations.json).
