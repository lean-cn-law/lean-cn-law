# 幼儿园体育活动：体育法第34条

[English](../../en/topics/administrative/sports-kindergarten-activities.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/KindergartenSportsActivities.lean) · [映射分片](../../mapping/administrative/sports-kindergarten-activities.md)

《体育法》第34条规定：幼儿园应当为学前儿童提供适宜的室内外活动场地和体育设施、器材，开展符合学前儿童特点的体育活动。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：适宜性及符合学前儿童特点的具体认定。

## 模型核到的边界

- **第34条**：幼儿园为学前儿童提供适宜的室内外活动场地和体育设施、器材 ∧ 开展符合学前儿童特点的体育活动。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“适宜的室内外活动场地”**：标准。
2. **“符合学前儿童特点”**：活动设计判断。

## 范围与验证

- 模型证明的是第34条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
