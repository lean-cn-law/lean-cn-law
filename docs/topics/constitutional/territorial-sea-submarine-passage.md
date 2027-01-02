# 外国潜水艇通过领海的义务：领海及毗连区法第7条

[English](../../en/topics/constitutional/territorial-sea-submarine-passage.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/SubmarinePassage.lean) · [映射分片](../../mapping/constitutional/territorial-sea-submarine-passage.md)

《领海及毗连区法》第7条规定：外国潜水艇和其他潜水器通过中华人民共和国领海，必须在海面航行，并展示其旗帜。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：通过行为与义务履行的具体认定。

## 模型核到的边界

- **第7条**：外国潜水艇和其他潜水器通过中国领海 ∧ 在海面航行 ∧ 展示旗帜。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“展示其旗帜”**：旗帜展示方式与标准。
2. **“其他潜水器”**：范围认定。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/SubmarinePassage.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
