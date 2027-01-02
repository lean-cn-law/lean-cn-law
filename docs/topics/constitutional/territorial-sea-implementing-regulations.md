# 有关规定制定：领海及毗连区法第16条

[English](../../en/topics/constitutional/territorial-sea-implementing-regulations.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/ImplementingRegulations.lean) · [映射分片](../../mapping/constitutional/territorial-sea-implementing-regulations.md)

《领海及毗连区法》第16条规定：中华人民共和国政府依据本法制定有关规定。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：制定机关与依据的具体认定。

## 模型核到的边界

- **第16条**：中华人民共和国政府依据本法制定有关规定。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“有关规定”**：规定形式与效力。
2. **“依据本法”**：授权范围。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/ImplementingRegulations.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
