# 就业岗位、职业技能培训与优惠政策：社区矫正法第41条

[English](../../en/topics/procedural/community-corrections-employment-incentives.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/EmploymentIncentives.lean) · [映射分片](../../mapping/procedural/community-corrections-employment-incentives.md)

《社区矫正法》第41条规定：国家鼓励企业事业单位、社会组织为社区矫正对象提供就业岗位和职业技能培训。招用符合条件的社区矫正对象的企业，按照规定享受国家优惠政策。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“企业事业单位、社会组织”“就业岗位和职业技能培训”“符合条件的社区矫正对象”“按照规定”“国家优惠政策”的认定。

## 模型核到的边界

- **第41条第一句**：国家鼓励企业事业单位、社会组织 ∧ 提供就业岗位和职业技能培训。
- **第41条第二句**：招用符合条件对象的企业 ∧ 按照规定享受国家优惠政策。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“符合条件的社区矫正对象”**：条件。
2. **“国家优惠政策”**：范围。
3. **“按照规定”**：依据。

## 范围与验证

- 模型证明的是第41条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
