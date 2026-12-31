## Territorial Sea and Contiguous Zone Law Art. 9: designated sea lanes and traffic separation schemes

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 9: for navigational safety and other special needs, the PRC Government may require foreign ships transiting the PRC's territorial sea to use designated sea lanes or navigate in accordance with prescribed traffic separation schemes; specific measures are published by the PRC Government or its competent departments.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 9 (designated routes) | For navigational safety and special needs ∧ require foreign ships to use designated lanes or schemes ∧ measures published by government/competent dept → Article 9 satisfied. | `art9_designated_sea_routes_iff`, `art9_designated_sea_routes_negated_iff`, `art9_designated_sea_routes_edges` |

**Outside this module.** The assessment of navigational safety, designated route requirements and publishing authority — all determined by external norms or facts.

**Scope note.** Article 9 is a three-way conjunction; “may require” is treated as a discretionary requirement input. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第009条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-designated-routes.json`](../../../../data/semantic_coverage/territorial-sea-designated-routes.json).
