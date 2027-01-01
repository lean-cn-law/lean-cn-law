# 城乡产业协同发展与联农带农：乡村振兴促进法第56条

[English](../../en/topics/economic/rural-revitalization-industry-coordination.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/IndustryCoordination.lean) · [映射分片](../../mapping/economic/rural-revitalization-industry-coordination.md)

《乡村振兴促进法》第56条规定县级以上人民政府促进城乡产业协同发展、健全联农带农激励机制并实现乡村经济多元化和农业全产业链发展。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：三项要求的具体认定与“联农带农激励机制”等概念解释。

## 模型核到的边界

- **第56条**：促进城乡产业协同发展 ∧ 在保障农民主体地位基础上健全联农带农激励机制 ∧ 实现乡村经济多元化和农业全产业链发展。

## 算例与边界

- 三项要求全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“在保障农民主体地位的基础上”**：是否作为第2项义务的独立前提条件。
2. **“联农带农激励机制”**：具体形式与认定标准。

## 范围与验证

- 模型证明的是第56条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/IndustryCoordination.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
