## Territorial Sea and Contiguous Zone Law Art. 11: approval and handling of research and marine operations

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 11: any international organization, foreign organization or individual conducting scientific research, marine operations or other activities in PRC territorial sea shall obtain approval from the PRC Government or its competent department and comply with PRC laws and regulations; those violating the preceding paragraph by illegally entering PRC territorial sea for such activities shall be handled by PRC relevant authorities according to law.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11(1) | International/foreign org or individual ∧ conducts research/marine operations in PRC territorial sea ∧ approved ∧ complies with PRC laws/regulations → Article 11(1) satisfied. | `art11_research_activities_iff`, `art11_research_activities_negated_iff`, `art11_research_activities_edges` |
| Article 11(2) | Violates preceding paragraph ∧ illegally enters PRC territorial sea for research/marine operations ∧ handled by PRC relevant authorities per law → Article 11(2) satisfied. | `art11_illegal_research_handling_iff`, `art11_illegal_research_handling_negated_iff`, `art11_illegal_research_handling_edges` |

**Outside this module.** The assessment of subjects, activities, approval, compliance and handling — all determined by external norms or facts.

**Scope note.** Article 11 is verified in two paragraphs, each a conjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-research-operations.json`](../../../../data/semantic_coverage/territorial-sea-research-operations.json).
