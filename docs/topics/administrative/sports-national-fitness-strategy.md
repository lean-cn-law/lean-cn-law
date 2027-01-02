# 全民健身战略：体育法第16条

[English](../../en/topics/administrative/sports-national-fitness-strategy.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/NationalFitnessStrategy.lean) · [映射分片](../../mapping/administrative/sports-national-fitness-strategy.md)

《体育法》第16条规定：国家实施全民健身战略，构建全民健身公共服务体系，鼓励和支持公民参加健身活动，促进全民健身与全民健康深度融合。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各项举措及深度融合的具体认定。

## 模型核到的边界

- **第16条**：实施全民健身战略 ∧ 构建全民健身公共服务体系 ∧ 鼓励和支持公民参加健身活动 ∧ 促进全民健身与全民健康深度融合。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“全民健身公共服务体系”**：构成范围。
2. **“深度融合”**：评价标准与部门协作机制。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.NationalFitnessStrategy`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalFitnessStrategy.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
