## Sports Law Art. 41: sports school construction and competitive sports reserve talent training

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 41: the State strengthens the construction of sports schools and traditional sports characteristic schools, encourages and supports amateur sports training, and cultivates outstanding reserve talents for competitive sports.

Module `CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining`, namespace `CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 41 (reserve talent training) | Strengthen sports schools and traditional characteristic schools ∧ encourage/support amateur training ∧ cultivate outstanding reserve talents → Article 41 satisfied. | `art41_reserve_talent_training_iff`, `art41_reserve_talent_training_negated_iff`, `art41_reserve_talent_training_edges` |

**Outside this module.** The assessment of school construction, amateur sports training and reserve talent cultivation — all determined by external norms or facts.

**Scope note.** Article 41 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第041条.md`; national coverage entries are in [`data/semantic_coverage/sports-reserve-talent-training.json`](../../../../data/semantic_coverage/sports-reserve-talent-training.json).
