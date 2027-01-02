# 表彰与奖励：非物质文化遗产法第10条

[English](../../en/topics/administrative/intangible-heritage-commendation-rewards.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/CommendationAndRewards.lean) · [映射分片](../../mapping/administrative/intangible-heritage-commendation-rewards.md)

《非物质文化遗产法》第10条规定对在非物质文化遗产保护工作中做出显著贡献的组织和个人，按照国家有关规定予以表彰、奖励。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：显著贡献及表彰奖励的具体认定。

## 模型核到的边界

- **第10条**：组织和个人做出显著贡献 ∧ 按照国家有关规定予以表彰、奖励。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“显著贡献”**：评定标准与程序。
2. **“国家有关规定”**：表彰奖励规范依据。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/CommendationAndRewards.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
