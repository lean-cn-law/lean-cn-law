# 学生（青年）运动会与学校体育运动会：体育法第28条

[English](../../en/topics/administrative/sports-student-youth-games.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/StudentYouthGames.lean) · [映射分片](../../mapping/administrative/sports-student-youth-games.md)

《体育法》第28条规定：国家定期举办全国学生（青年）运动会。地方各级人民政府应当结合实际，定期组织本地区学生（青年）运动会。学校应当每学年至少举办一次全校性的体育运动会。鼓励公共体育场地设施免费向学校开放使用，为学校举办体育运动会提供服务保障。鼓励学校开展多种形式的学生体育交流活动。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：定期、每学年至少一次、结合实际等具体认定。

## 模型核到的边界

- **第28条**：国家定期举办全国学生（青年）运动会 ∧ 地方各级政府结合实际定期组织本地区学生（青年）运动会 ∧ 学校每学年至少举办一次全校性体育运动会 ∧ 公共体育场地设施免费开放并保障服务 ∧ 学校开展多种形式学生体育交流活动。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“每学年至少举办一次”**：学年起止与计数方式。
2. **“鼓励”**：第三、四款鼓励性规范的效力。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.StudentYouthGames`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StudentYouthGames.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
