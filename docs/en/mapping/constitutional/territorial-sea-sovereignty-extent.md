## Territorial Sea and Contiguous Zone Law Art. 5: spatial extent of territorial sea sovereignty

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 5: the PRC's sovereignty over its territorial sea extends to the airspace above it, its seabed and its subsoil.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 5 (sovereignty extent) | Sovereignty extends to airspace ∧ seabed ∧ subsoil → Article 5 satisfied. | `art5_territorial_sea_sovereignty_extent_iff`, `art5_territorial_sea_sovereignty_extent_negated_iff`, `art5_territorial_sea_sovereignty_extent_edges` |

**Outside this module.** The assessment of spatial extent of sovereignty — all determined by external norms or facts.

**Scope note.** Article 5 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第005条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-sovereignty-extent.json`](../../../../data/semantic_coverage/territorial-sea-sovereignty-extent.json).
