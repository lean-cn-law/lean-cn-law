# 体育赛事标志保护与现场信息采集传播限制：体育法第52条

[English](../../en/topics/administrative/sports-event-symbols-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsEventSymbolsAndRights.lean) · [映射分片](../../mapping/administrative/sports-event-symbols-rights.md)

《体育法》第52条规定：在中国境内举办的体育赛事，其名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护。未经体育赛事活动组织者等相关权利人许可，不得以营利为目的采集或者传播体育赛事活动现场图片、音视频等信息。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：标志保护规定与现场信息采集传播限制的具体认定。

## 模型核到的边界

- **第52条**：赛事标志按照国家有关规定予以保护 ∧ 未经许可不得以营利为目的采集或传播现场图片、音视频等信息。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“相关权利人”**：权利主体范围。
2. **“以营利为目的”**：认定标准与新闻报道例外。

## 范围与验证

- 模型证明的是第52条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
