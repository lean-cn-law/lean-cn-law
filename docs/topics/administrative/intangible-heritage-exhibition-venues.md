# 展示场所和传承场所的设立与使用：非物质文化遗产法第36条

[English](../../en/topics/administrative/intangible-heritage-exhibition-venues.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ExhibitionAndInheritanceVenues.lean) · [映射分片](../../mapping/administrative/intangible-heritage-exhibition-venues.md)

《非物质文化遗产法》第36条规定国家鼓励和支持公民、法人和其他组织依法设立非物质文化遗产展示场所和传承场所，展示和传承代表性项目。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：场所设立、鼓励支持与展示传承行为的具体认定。

## 模型核到的边界

- **第36条**：鼓励和支持依法设立展示场所和传承场所 ∧ 展示和传承代表性项目。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“展示场所和传承场所”**：场所范围与功能区分。
2. **“依法设立”**：设立程序与行业准入。

## 范围与验证

- 模型证明的是第36条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ExhibitionAndInheritanceVenues.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
