# 鼓励、支持社会力量参与：社区矫正法第13条

[English](../../en/topics/procedural/community-corrections-social-forces.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/SocialForces.lean) · [映射分片](../../mapping/procedural/community-corrections-social-forces.md)

《社区矫正法》第13条规定：国家鼓励、支持企业事业单位、社会组织、志愿者等社会力量依法参与社区矫正工作。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“企业事业单位、社会组织、志愿者等社会力量”“依法参与社区矫正工作”的认定。

## 模型核到的边界

- **第13条**：国家鼓励、支持 ∧ 社会力量 ∧ 依法参与 → 要求成立。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“社会力量”**：范围。
2. **“依法参与”**：方式。
3. **“鼓励、支持”**：措施。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
