## Sports Law Art. 59: anti-doping science and technology research and promotion

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 59: the State encourages anti-doping science and technology research and promotes advanced anti-doping technologies, equipment and methods.

Module `CnLaw.Semantics.Administrative.Sports.AntiDopingResearch`, namespace `CnLaw.Semantics.Administrative.Sports.AntiDopingResearch`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 59 (research and promotion) | State encourages anti-doping science/technology research ∧ promotes advanced anti-doping technologies, equipment and methods → Article 59 satisfied. | `art59_anti_doping_research_iff`, `art59_anti_doping_research_negated_iff`, `art59_anti_doping_research_edges` |

**Outside this module.** The assessment of scientific research and promotion of advanced technologies, equipment and methods — all determined by external norms or facts.

**Scope note.** Article 59 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingResearch`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingResearch.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第059条.md`; national coverage entries are in [`data/semantic_coverage/sports-anti-doping-research.json`](../../../../data/semantic_coverage/sports-anti-doping-research.json).
