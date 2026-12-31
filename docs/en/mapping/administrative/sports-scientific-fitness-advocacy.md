## Sports Law Art. 17: scientific fitness concept

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 17: the State advocates that citizens establish and practise the scientific fitness concept, proactively learn fitness knowledge, and actively participate in fitness activities.

Module `CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy`, namespace `CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 17 (scientific fitness advocacy) | Establish and practise scientific fitness concept ∧ proactively learn fitness knowledge ∧ actively participate in fitness activities → Article 17 satisfied. | `art17_scientific_fitness_advocacy_iff`, `art17_scientific_fitness_advocacy_negated_iff`, `art17_scientific_fitness_advocacy_edges` |

**Outside this module.** The assessment of “scientific fitness concept”, “fitness knowledge” and “fitness activities” — all determined by external norms or facts.

**Scope note.** Article 17 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第017条.md`; national coverage entries are in [`data/semantic_coverage/sports-scientific-fitness-advocacy.json`](../../../../data/semantic_coverage/sports-scientific-fitness-advocacy.json).
