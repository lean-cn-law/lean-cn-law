# 公益性家庭教育服务活动：家庭教育促进法第10条

[English](../../en/topics/social/family-education-public-welfare.md) · [Lean 模型](../../../CnLaw/Semantics/Social/FamilyEducation/PublicWelfareServicesPromotion.lean) · [映射分片](../../mapping/social/family-education-public-welfare.md)

《家庭教育促进法》第10条规定：国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。

## 法源与范围

- 《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）。
- 与既有 `FamilyEducation` 模块不重复。
- 未纳入：主体范围、公益性活动与国家鼓励支持的具体认定。

## 模型核到的边界

- **第10条**：企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动 ∧ 国家鼓励和支持。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“公益性”**：公益认定标准。
2. **“依法开展”**：许可与监管要求。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/FamilyEducation/PublicWelfareServicesPromotion.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
