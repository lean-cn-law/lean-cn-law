## Sports Law Art. 8: traditional sports projects and minority traditional sports games

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 8: the State encourages and supports the discovery, organization, protection, promotion and innovation of fine traditional ethnic, folk and customary sports projects, and regularly holds traditional sports games for ethnic minorities.

Module `CnLaw.Semantics.Administrative.Sports.TraditionalSports`, namespace `CnLaw.Semantics.Administrative.Sports.TraditionalSports`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 8 (traditional sports projects) | State encourages/supports discovery, organization, protection, promotion and innovation of traditional sports projects ∧ regularly holds minority traditional sports games → Article 8 satisfied. | `art8_traditional_sports_iff`, `art8_traditional_sports_negated_iff`, `art8_traditional_sports_edges` |

**Outside this module.** The assessment of “fine traditional ethnic, folk and customary sports projects” and the five activities — all determined by external norms or facts; the frequency of “regularly holds” is outside this model.

**Scope note.** Article 8 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.TraditionalSports`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.TraditionalSports.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第008条.md`; national coverage entries are in [`data/semantic_coverage/sports-traditional-projects.json`](../../../../data/semantic_coverage/sports-traditional-projects.json).
