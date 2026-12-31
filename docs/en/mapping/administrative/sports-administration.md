## Sports Law Art. 4: sports administration system

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 4: the State Council sports administrative department is in charge of national sports work; other relevant State Council departments manage related sports work within their respective duties; local people's governments at or above the county level sports administrative departments are in charge of sports work within their administrative regions; other relevant local departments manage related sports work within their respective duties.

Module `CnLaw.Semantics.Administrative.Sports.Administration`, namespace `CnLaw.Semantics.Administrative.Sports.Administration`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 4(1) | State Council sports department leads national sports work ∧ other State Council departments manage within duties → Article 4 satisfied. | `art4_administration_iff`, `art4_administration_negated_iff`, `art4_administration_edges` |
| Article 4(2) (supporting) | Local sports departments at or above county level lead regional sports work ∧ other local departments manage within duties; article and paragraph pinned by theorem. | `art4_administration_iff`, `art4_supporting_provision` |

**Outside this module.** The assessment of departmental duties and leadership/management relationships — all determined by external norms or facts.

**Scope note.** Article 4 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.Administration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Administration.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第004条.md`; national coverage entries are in [`data/semantic_coverage/sports-administration.json`](../../../../data/semantic_coverage/sports-administration.json).
