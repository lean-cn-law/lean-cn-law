# 立法目的：涉外民事关系法律适用法第1条

[English](../../en/topics/procedural/foreign-related-civil-law-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/ForeignRelated/Purpose.lean) · [映射分片](../../mapping/procedural/foreign-related-civil-law-purpose.md)

《涉外民事关系法律适用法》第1条规定：为了明确涉外民事关系的法律适用，合理解决涉外民事争议，维护当事人的合法权益，制定本法。

## 法源与范围

- 《中华人民共和国涉外民事关系法律适用法》（cn_03_022，2010-10-28 通过，2011-04-01 施行）。
- 既有 `GeneralProvisions` 模块不含第1条，本模块不重复。
- 未纳入：三项目的实现及具体认定。

## 模型核到的边界

- **第1条**：明确涉外民事关系的法律适用 ∧ 合理解决涉外民事争议 ∧ 维护当事人的合法权益。

## 算例与边界

- 三项目的全部成立时成立；任一目的否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“明确涉外民事关系的法律适用”**：立法目的条款的规范效力。
2. **“合理解决”与“合法权益”**：解释与适用中的作用。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.ForeignRelated.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Purpose.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
