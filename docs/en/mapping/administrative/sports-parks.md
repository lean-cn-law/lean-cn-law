## Sports Law Art. 85: sports park construction and free opening

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 85: the State promotes the construction of sports parks, encourages localities to develop characteristic sports parks in light of local conditions, promotes the free opening of sports parks, and meets citizens' sports fitness needs.

Module `CnLaw.Semantics.Administrative.Sports.SportsParks`, namespace `CnLaw.Semantics.Administrative.Sports.SportsParks`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 85 (sports parks) | Promote sports park construction ∧ encourage local characteristic parks ∧ promote free opening ∧ meet citizens' fitness needs → Article 85 satisfied. | `art85_sports_parks_iff`, `art85_sports_parks_negated_iff`, `art85_sports_parks_edges` |

**Outside this module.** The assessment of sports park construction, characteristic development, free opening and fitness needs — all determined by external norms or facts.

**Scope note.** Article 85 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsParks`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsParks.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第085条.md`; national coverage entries are in [`data/semantic_coverage/sports-parks.json`](../../../../data/semantic_coverage/sports-parks.json).
