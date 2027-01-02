# 针对性矫正方案与分类管理、个别化矫正：社区矫正法第24条

[English](../../en/topics/procedural/community-corrections-correction-plan.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/CorrectionPlan.lean) · [映射分片](../../mapping/procedural/community-corrections-correction-plan.md)

《社区矫正法》第24条规定：社区矫正机构应当根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况，制定有针对性的矫正方案，实现分类管理、个别化矫正。矫正方案应当根据社区矫正对象的表现等情况相应调整。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“裁判内容和……等情况”“有针对性的矫正方案”“分类管理、个别化矫正”“社区矫正对象的表现等情况”的认定。

## 模型核到的边界

- **第24条第一句**：根据裁判内容和对象情况 ∧ 制定针对性方案 ∧ 实现分类管理、个别化矫正。
- **第24条第二句**：根据表现等情况 ∧ 相应调整方案。

## 算例与边界

- 三要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“等情况”**：因素范围。
2. **“有针对性的矫正方案”**：内容与形式。
3. **“分类管理、个别化矫正”**：标准。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
