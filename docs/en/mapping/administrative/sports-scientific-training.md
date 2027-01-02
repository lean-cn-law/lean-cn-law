## Sports Law Art. 43: scientific and civilized training and athletes' physical and mental health

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 43: the State strengthens scientific and technological research, development and application in sports training, implements scientific and civilized training for athletes, and safeguards athletes' physical and mental health.

Module `CnLaw.Semantics.Administrative.Sports.ScientificTraining`, namespace `CnLaw.Semantics.Administrative.Sports.ScientificTraining`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 43 (scientific and civilized training) | Strengthen sports training science/tech research, development, application ∧ implement scientific and civilized training ∧ safeguard physical and mental health → Article 43 satisfied. | `art43_scientific_training_iff`, `art43_scientific_training_negated_iff`, `art43_scientific_training_edges` |

**Outside this module.** The assessment of science/technology research and application, scientific and civilized training, and physical and mental health — all determined by external norms or facts.

**Scope note.** Article 43 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ScientificTraining`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScientificTraining.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第043条.md`; national coverage entries are in [`data/semantic_coverage/sports-scientific-training.json`](../../../../data/semantic_coverage/sports-scientific-training.json).
