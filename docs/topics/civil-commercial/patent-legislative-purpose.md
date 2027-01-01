# 立法目的：专利法第1条

[English](../../en/topics/civil-commercial/patent-legislative-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentLegislativePurpose.lean) · [映射分片](../../mapping/civil-commercial/patent-legislative-purpose.md)

《专利法》第1条规定立法目的：保护专利权人合法权益、鼓励发明创造、推动发明创造应用、提高创新能力、促进科学技术进步、促进经济社会发展。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：六项立法目的实现情况的具体认定。

## 模型核到的边界

- **第1条**：保护专利权人合法权益 ∧ 鼓励发明创造 ∧ 推动发明创造的应用 ∧ 提高创新能力 ∧ 促进科学技术进步 ∧ 促进经济社会发展。

## 算例与边界

- 六项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **立法目的条款的可裁判性**：第1条能否单独作为解释或裁判依据。
2. **“经济社会发展”**：与竞争政策、公共利益限制的关系。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentLegislativePurpose.lean --check-downstream`：生成 21 个候选（21 有效、0 无效），拦截 21/21，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
