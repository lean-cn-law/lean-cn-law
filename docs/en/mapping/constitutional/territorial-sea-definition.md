## Territorial Sea and Contiguous Zone Law Art. 2: territorial sea, land territory and internal waters

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 2: the PRC's territorial sea is the belt of sea adjacent to its land territory and internal waters; its land territory includes the PRC mainland and coastal islands, Taiwan and its affiliated islands including Diaoyu Island, Penghu Islands, Dongsha Islands, Xisha Islands, Zhongsha Islands, Nansha Islands and all other islands belonging to the PRC; waters landward of the territorial sea baseline are internal waters.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2(1) | PRC territorial sea is the belt adjacent to land territory and internal waters → Article 2(1) satisfied. | `art2_territorial_sea_belt_iff`, `art2_territorial_sea_belt_negated_iff`, `art2_territorial_sea_belt_edges` |
| Article 2(2) | PRC land territory includes listed mainland, islands, archipelagos and others → Article 2(2) satisfied. | `art2_land_territory_enumeration_iff`, `art2_land_territory_enumeration_negated_iff`, `art2_land_territory_enumeration_edges` |
| Article 2(3) | Waters landward of baseline are internal waters → Article 2(3) satisfied. | `art2_internal_waters_definition_iff`, `art2_internal_waters_definition_negated_iff`, `art2_internal_waters_definition_edges` |

**Outside this module.** The assessment of adjacency, island scope and baselines — all determined by external norms or facts.

**Scope note.** Article 2 is verified in three paragraphs, each a definitional fact. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-definition.json`](../../../../data/semantic_coverage/territorial-sea-definition.json).
