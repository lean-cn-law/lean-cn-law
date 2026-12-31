## Sports Law Art. 1: legislative purposes

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 1: in order to promote the cause of sports, carry forward the Chinese sports spirit, cultivate Chinese sports culture, develop sports activities, enhance the people's physical fitness, and in accordance with the Constitution, this Law is enacted.

Module `CnLaw.Semantics.Administrative.Sports.Purpose`, namespace `CnLaw.Semantics.Administrative.Sports.Purpose`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purposes) | Promote sports cause ∧ carry forward Chinese sports spirit ∧ cultivate Chinese sports culture ∧ develop sports activities ∧ enhance people's physical fitness ∧ in accordance with the Constitution → Article 1 satisfied. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Outside this module.** The assessment of the six purposes and the constitutional basis — all determined by external norms or facts.

**Scope note.** Article 1 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Purpose.lean --check-downstream` (candidate and kill counts below); `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/sports-purpose.json`](../../../../data/semantic_coverage/sports-purpose.json).
