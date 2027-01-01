# 农业支持保护体系与财政投入保障：乡村振兴促进法第58条

[English](../../en/topics/economic/rural-revitalization-fiscal-support.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/FiscalSupport.lean) · [映射分片](../../mapping/economic/rural-revitalization-fiscal-support.md)

《乡村振兴促进法》第58条分三款规定农业支持保护体系、财政投入保障、省级政府债券及涉农资金绩效管理。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务履行情况与“依法”“预算绩效管理”等概念解释。

## 模型核到的边界

- **第58条第1款**：建立健全农业支持保护体系 ∧ 建立健全财政投入保障制度 ∧ 优先保障乡村振兴财政投入 ∧ 投入力度不断增强 ∧ 总量持续增加 ∧ 与目标任务相适应。
- **第58条第2款**：省级人民政府依法发行政府债券 ∧ 债券用于现代农业设施建设和乡村建设。
- **第58条第3款**：完善涉农资金统筹整合长效机制 ∧ 强化财政资金监督管理 ∧ 全面实施预算绩效管理 ∧ 提高财政资金使用效益。

## 算例与边界

- 第1款六项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第3款四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“与乡村振兴目标任务相适应”**：判断基准及动态调整。
2. **第2款“可以依法发行政府债券”**：授权范围与用途限制的法律效果。
3. **第3款“全面实施预算绩效管理”**：是否包括事前评估及评价结果应用。

## 范围与验证

- 模型证明的是第58条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FiscalSupport.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
