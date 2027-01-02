# 领海主权的空间范围：领海及毗连区法第5条

[English](../../en/topics/constitutional/territorial-sea-sovereignty-extent.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaSovereigntyExtent.lean) · [映射分片](../../mapping/constitutional/territorial-sea-sovereignty-extent.md)

《领海及毗连区法》第5条规定：中华人民共和国对领海的主权及于领海上空、领海的海床及底土。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：主权及于范围的具体认定。

## 模型核到的边界

- **第5条**：主权及于领海上空 ∧ 海床 ∧ 底土。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“领海上空”**：垂直界限。
2. **“海床及底土”**：与传统海洋法制度衔接。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaSovereigntyExtent.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
