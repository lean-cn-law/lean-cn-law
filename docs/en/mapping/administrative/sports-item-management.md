## Sports Law Art. 104: sports item management system

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 104: the State establishes a sports item management system, and newly established sports items are recognized by the State Council sports administrative department; the sports item catalogue is published once every four years.

Module `CnLaw.Semantics.Administrative.Sports.SportsItemManagement`, namespace `CnLaw.Semantics.Administrative.Sports.SportsItemManagement`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 104(1) | State establishes sports item management system ∧ new items recognized by State Council sports department → Article 104 satisfied. | `art104_sports_item_management_iff`, `art104_sports_item_management_negated_iff`, `art104_sports_item_management_edges` |
| Article 104(2) (supporting) | Sports item catalogue published once every four years; article and paragraph pinned by theorem. | `art104_sports_item_management_iff`, `art104_supporting_provision` |

**Outside this module.** The assessment of the management system, recognizing body and publication cycle — all determined by external norms or facts.

**Scope note.** Article 104 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsItemManagement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsItemManagement.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第104条.md`; national coverage entries are in [`data/semantic_coverage/sports-item-management.json`](../../../../data/semantic_coverage/sports-item-management.json).
