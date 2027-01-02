# 施行日期：非物质文化遗产法第45条

[English](../../en/topics/administrative/intangible-heritage-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/Commencement.lean) · [映射分片](../../mapping/administrative/intangible-heritage-commencement.md)

《非物质文化遗产法》第45条规定：本法自2011年6月1日起施行。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：施行日期之外的具体施行效果。

## 模型核到的边界

- **第45条**：施行日期为有效的 2011 年 6 月 1 日 ∧ 本法自该日起施行。

## 算例与边界

- 2011-06-01 且施行事实成立时成立；2011-06-02、2011-05-31、2012-06-01 或施行事实否定时否定；施行事实未定时未定。

## 待法学复核的问题

1. **“2011年6月1日起施行”**：与相关配套规定时间效力的衔接。

## 范围与验证

- 模型证明的是第45条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Commencement.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
