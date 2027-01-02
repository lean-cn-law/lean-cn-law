# 公共体育场地设施规划、程序与无障碍建设：体育法第82条

[English](../../en/topics/administrative/sports-public-venues-accessibility.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/PublicVenuesPlanningAccessibility.lean) · [映射分片](../../mapping/administrative/sports-public-venues-accessibility.md)

《体育法》第82条规定：县级以上地方人民政府应当将本行政区域内公共体育场地设施的建设纳入国民经济和社会发展规划、国土空间规划，未经法定程序不得变更。公共体育场地设施的规划设计和竣工验收，应当征求本级人民政府体育行政部门意见。公共体育场地设施的设计和建设，应当符合国家无障碍环境建设要求，有效满足老年人、残疾人等特定群体的无障碍需求。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：规划纳入、程序意见与无障碍建设要求的具体认定。

## 模型核到的边界

- **第82条**：纳入发展规划和国土空间规划 ∧ 未经法定程序不得变更 ∧ 规划设计及竣工验收征求意见 ∧ 符合国家无障碍环境建设要求 ∧ 有效满足特定群体无障碍需求。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“未经法定程序不得变更”**：变更程序范围。
2. **“国家无障碍环境建设要求”**：标准适用版本。

## 范围与验证

- 模型证明的是第82条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
