# 职业技能培训、就业指导与在校学生学业帮扶：社区矫正法第37条

[English](../../en/topics/procedural/community-corrections-employment-support.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/EmploymentSupport.lean) · [映射分片](../../mapping/procedural/community-corrections-employment-support.md)

《社区矫正法》第37条规定：社区矫正机构可以协调有关部门和单位，依法对就业困难的社区矫正对象开展职业技能培训、就业指导，帮助社区矫正对象中的在校学生完成学业。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“协调有关部门和单位”“就业困难”“职业技能培训、就业指导”“在校学生”“完成学业”的认定。

## 模型核到的边界

- **第37条（就业帮扶）**：协调部门单位 ∧ 就业困难 ∧ 职业技能培训 ∧ 就业指导。
- **第37条（学业帮扶）**：在校学生 ∧ 帮助完成学业。

## 算例与边界

- 四要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“就业困难”**：认定。
2. **“职业技能培训、就业指导”**：形式。
3. **“在校学生”**：范围。

## 范围与验证

- 模型证明的是第37条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
