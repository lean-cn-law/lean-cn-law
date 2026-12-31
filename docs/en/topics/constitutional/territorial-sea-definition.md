# Territorial sea, land territory and internal waters: Territorial Sea and Contiguous Zone Law Art. 2

[中文](../../../topics/constitutional/territorial-sea-definition.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaDefinition.lean) · [Mapping](../../mapping/constitutional/territorial-sea-definition.md)

Article 2 of the Territorial Sea and Contiguous Zone Law provides: 中华人民共和国领海为邻接中华人民共和国陆地领土和内水的一带海域。中华人民共和国的陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及其包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中华人民共和国的岛屿。中华人民共和国领海基线向陆地一侧的水域为中华人民共和国的内水。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of adjacency, island scope and baselines.

## Boundaries proved by the model

- **Article 2(1)**: the PRC's territorial sea is the belt of sea adjacent to its land territory and internal waters.
- **Article 2(2)**: PRC land territory includes the listed mainland, islands, archipelagos and all other islands belonging to the PRC.
- **Article 2(3)**: waters landward of the territorial sea baseline are internal waters.

## Examples and boundaries

- Three paragraphs modelled separately, each a definitional fact.

## Questions for legal review

1. **“Territorial sea baseline”**: method of baseline determination.
2. **“All other islands belonging to the PRC”**: scope determination.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
