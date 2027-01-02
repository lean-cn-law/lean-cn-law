# 施行日期：涉外民事关系法律适用法第52条

[English](../../en/topics/procedural/foreign-related-civil-law-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/ForeignRelated/Commencement.lean) · [映射分片](../../mapping/procedural/foreign-related-civil-law-commencement.md)

《涉外民事关系法律适用法》第52条规定：本法自2011年4月1日起施行。

## 法源与范围

- 《中华人民共和国涉外民事关系法律适用法》（cn_03_022，2010-10-28 通过，2011-04-01 施行）。
- 与既有模块不重复。
- 未纳入：施行日期之外的具体施行效果。

## 模型核到的边界

- **第52条**：施行日期为有效的 2011 年 4 月 1 日 ∧ 本法自该日起施行。

## 算例与边界

- 2011-04-01 且施行事实成立时成立；2011-04-02、2011-04-31（无效日期）、2012-04-01 或施行事实否定时否定；施行事实未定时未定。

## 待法学复核的问题

1. **“2011年4月1日起施行”**：施行日期与相关司法解释时间效力的衔接。

## 范围与验证

- 模型证明的是第52条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.ForeignRelated.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Commencement.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
