# 运动员和运动队的选拔与组建：体育法第49条

[English](../../en/topics/administrative/sports-athlete-selection.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AthleteSelection.lean) · [映射分片](../../mapping/administrative/sports-athlete-selection.md)

《体育法》第49条规定：代表国家和地方参加国际、国内重大体育赛事的运动员和运动队，应当按照公开、公平、择优的原则选拔和组建。运动员选拔和运动队组建办法由国务院体育行政部门规定。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：选拔原则与办法的具体认定。

## 模型核到的边界

- **第49条**：按照公开、公平、择优原则选拔和组建运动员和运动队 ∧ 国务院体育行政部门规定选拔组建办法。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“公开、公平、择优”**：三项原则的冲突与优先。
2. **“重大体育赛事”**：范围认定。

## 范围与验证

- 模型证明的是第49条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteSelection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteSelection.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
