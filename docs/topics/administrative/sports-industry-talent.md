# 体育产业专业人才培养：体育法第75条

[English](../../en/topics/administrative/sports-industry-talent.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryTalent.lean) · [映射分片](../../mapping/administrative/sports-industry-talent.md)

《体育法》第75条规定：国家鼓励有条件的高等学校设置体育产业相关专业，开展校企合作，加强职业教育和培训，培养体育产业专业人才，形成有效支撑体育产业发展的人才队伍。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：专业设置、校企合作、职业培训、人才培养与人才队伍的具体认定。

## 模型核到的边界

- **第75条**：鼓励高校设置相关专业 ∧ 开展校企合作 ∧ 加强职业教育和培训 ∧ 培养专业人才 ∧ 形成支撑产业发展的人才队伍。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“有条件的高等学校”**：条件与审批。
2. **“有效支撑体育产业发展的人才队伍”**：评价指标。

## 范围与验证

- 模型证明的是第75条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
