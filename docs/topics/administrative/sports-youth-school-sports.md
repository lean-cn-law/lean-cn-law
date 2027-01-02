# 青少年和学校体育：体育法第10条

[English](../../en/topics/administrative/sports-youth-school-sports.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/YouthAndSchoolSports.lean) · [映射分片](../../mapping/administrative/sports-youth-school-sports.md)

《体育法》第10条规定：国家优先发展青少年和学校体育，坚持体育和教育融合，文化学习和体育锻炼协调，体魄与人格并重，促进青少年全面发展。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各项要求及全面发展的具体认定。

## 模型核到的边界

- **第10条**：优先发展青少年和学校体育 ∧ 坚持体育和教育融合 ∧ 文化学习和体育锻炼协调 ∧ 体魄与人格并重 ∧ 促进青少年全面发展。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“优先发展”**：资源优先配置的认定。
2. **“体魄与人格并重”**：评价标准。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
