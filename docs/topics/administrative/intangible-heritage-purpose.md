# 立法目的：非物质文化遗产法第1条

[English](../../en/topics/administrative/intangible-heritage-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/Purpose.lean) · [映射分片](../../mapping/administrative/intangible-heritage-purpose.md)

《非物质文化遗产法》第1条规定：为了继承和弘扬中华民族优秀传统文化，促进社会主义精神文明建设，加强非物质文化遗产保护、保存工作，制定本法。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：三项目的实现及具体认定。

## 模型核到的边界

- **第1条**：继承和弘扬中华民族优秀传统文化 ∧ 促进社会主义精神文明建设 ∧ 加强非物质文化遗产保护、保存工作。

## 算例与边界

- 三项目的全部成立时成立；任一目的否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“非物质文化遗产”**：概念范围与第2条定义关系。
2. **“保护、保存”**：两者区分与措施。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Purpose.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
