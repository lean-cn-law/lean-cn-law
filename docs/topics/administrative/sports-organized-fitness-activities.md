# 单位和群团组织组织全民健身活动：体育法第21条

[English](../../en/topics/administrative/sports-organized-fitness-activities.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/OrganizedFitnessActivities.lean) · [映射分片](../../mapping/administrative/sports-organized-fitness-activities.md)

《体育法》第21条规定：国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织应当根据各自特点，组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：主体范围、各自特点及活动形式的具体认定。

## 模型核到的边界

- **第21条**：属于指定单位或群团组织 ∧ 根据各自特点 ∧ 组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“等群团组织”**：开放式列举范围。
2. **“根据各自特点”**：组织方式与频次。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
