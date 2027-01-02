# 立法目的：社区矫正法第1条

[English](../../en/topics/procedural/community-corrections-legislative-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/LegislativePurpose.lean) · [映射分片](../../mapping/procedural/community-corrections-legislative-purpose.md)

《社区矫正法》第1条规定：为了推进和规范社区矫正工作，保障刑事判决、刑事裁定和暂予监外执行决定的正确执行，提高教育矫正质量，促进社区矫正对象顺利融入社会，预防和减少犯罪，根据宪法，制定本法。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：五项立法目的的认定。

## 模型核到的边界

- **第1条**：推进和规范工作 ∧ 保障刑事判决、裁定、暂予监外执行决定正确执行 ∧ 提高教育矫正质量 ∧ 促进顺利融入社会 ∧ 预防和减少犯罪。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“教育矫正质量”**：标准。
2. **“顺利融入社会”**：衡量。
3. **“推进和规范”**：与后续章节衔接。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
