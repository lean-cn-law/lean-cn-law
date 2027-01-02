## Sports Law Art. 2: principles of sports work

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 2: sports work upholds the leadership of the Communist Party of China, adheres to a people-centered approach, takes national fitness as the foundation, combines popularization with improvement, promotes balanced and full development of the sports cause, and advances the building of a leading sports nation and a healthy China.

Module `CnLaw.Semantics.Administrative.Sports.Principles`, namespace `CnLaw.Semantics.Administrative.Sports.Principles`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (principles of sports work) | Uphold CPC leadership ∧ people-centered ∧ national fitness as foundation ∧ combine popularization and improvement ∧ balanced and full development ∧ leading sports nation and healthy China → Article 2 satisfied. | `art2_work_principles_iff`, `art2_work_principles_negated_iff`, `art2_work_principles_edges` |

**Outside this module.** The assessment of the six principles — all determined by external norms or facts.

**Scope note.** Article 2 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.Principles`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Principles.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/sports-work-principles.json`](../../../../data/semantic_coverage/sports-work-principles.json).
