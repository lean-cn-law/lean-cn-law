## Sports Law Art. 12: sports science and technology

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 12: the State supports sports scientific research and technological innovation, cultivates sports science and technology talents, promotes the application of sports science and technology achievements, and raises the level of sports science and technology.

Module `CnLaw.Semantics.Administrative.Sports.ScienceTechnology`, namespace `CnLaw.Semantics.Administrative.Sports.ScienceTechnology`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 12 (sports science and technology) | Support sports research and tech innovation ∧ cultivate talents ∧ promote application of achievements ∧ raise science and technology level → Article 12 satisfied. | `art12_science_technology_iff`, `art12_science_technology_negated_iff`, `art12_science_technology_edges` |

**Outside this module.** The assessment of these measures and the level of sports science and technology — all determined by external norms or facts.

**Scope note.** Article 12 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ScienceTechnology`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScienceTechnology.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第012条.md`; national coverage entries are in [`data/semantic_coverage/sports-science-technology.json`](../../../../data/semantic_coverage/sports-science-technology.json).
