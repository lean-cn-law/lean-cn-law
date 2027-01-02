# 地方统筹配置体育场地设施：体育法第81条

[English](../../en/topics/administrative/sports-local-facilities-planning.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/LocalSportsFacilitiesPlanning.lean) · [映射分片](../../mapping/administrative/sports-local-facilities-planning.md)

《体育法》第81条规定：县级以上地方人民政府应当按照国家有关规定，根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要，统筹兼顾，优化配置各级各类体育场地设施，优先保障全民健身体育场地设施的建设和配置。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：规划因素、统筹优化与优先保障的具体认定。

## 模型核到的边界

- **第81条**：县级以上地方政府按规定 ∧ 根据经济社会人口环境与体育需要 ∧ 统筹兼顾 ∧ 优化配置各级各类场地设施 ∧ 优先保障全民健身场地建设和配置。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“上级有关规定”**：国家规定范围。
2. **“优先保障”**：优先程度的量化要求。

## 范围与验证

- 模型证明的是第81条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
