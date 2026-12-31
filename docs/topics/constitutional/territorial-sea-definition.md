# 领海与陆地领土、内水：领海及毗连区法第2条

[English](../../en/topics/constitutional/territorial-sea-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaDefinition.lean) · [映射分片](../../mapping/constitutional/territorial-sea-definition.md)

《领海及毗连区法》第2条规定：中华人民共和国领海为邻接中华人民共和国陆地领土和内水的一带海域。中华人民共和国的陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及其包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中华人民共和国的岛屿。中华人民共和国领海基线向陆地一侧的水域为中华人民共和国的内水。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：邻接关系、岛屿范围和基线的具体认定。

## 模型核到的边界

- **第2条第1款**：中国领海为邻接中国陆地领土和内水的一带海域。
- **第2条第2款**：中国陆地领土包括列举大陆、岛屿、群岛及其他属于中国的岛屿。
- **第2条第3款**：中国领海基线向陆地一侧水域为中国内水。

## 算例与边界

- 三款分别建模，各为界定性事实。

## 待法学复核的问题

1. **“领海基线”**：基线确定方法。
2. **“其他一切属于中华人民共和国的岛屿”**：范围认定。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaDefinition.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
