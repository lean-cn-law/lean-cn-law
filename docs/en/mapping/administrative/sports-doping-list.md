## Sports Law Art. 56: doping list

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 56: the State Council sports administrative department, together with drug regulation, health, commerce, customs and other departments, formulates and publishes the doping list and dynamically adjusts it.

Module `CnLaw.Semantics.Administrative.Sports.DopingList`, namespace `CnLaw.Semantics.Administrative.Sports.DopingList`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 56 (doping list) | Formulate and publish doping list ∧ dynamically adjust it → Article 56 satisfied. | `art56_doping_list_iff`, `art56_doping_list_negated_iff`, `art56_doping_list_edges` |

**Outside this module.** The assessment of the content of the doping list and dynamic adjustment methods — all determined by external norms or facts.

**Scope note.** Article 56 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.DopingList`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingList.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第056条.md`; national coverage entries are in [`data/semantic_coverage/sports-doping-list.json`](../../../../data/semantic_coverage/sports-doping-list.json).
