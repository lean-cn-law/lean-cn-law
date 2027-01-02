# 保护宣传与社会意识：非物质文化遗产法第8条

[English](../../en/topics/administrative/intangible-heritage-publicity-awareness.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/PublicityAndAwareness.lean) · [映射分片](../../mapping/administrative/intangible-heritage-publicity-awareness.md)

《非物质文化遗产法》第8条规定县级以上人民政府应当加强对非物质文化遗产保护工作的宣传，提高全社会保护非物质文化遗产的意识。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：政府层级、宣传工作与全社会意识的具体认定。

## 模型核到的边界

- **第8条**：县级以上人民政府 ∧ 加强保护工作宣传 ∧ 提高全社会保护意识。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“宣传”**：宣传形式与范围。
2. **“提高全社会……意识”**：效果性要求的评价。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PublicityAndAwareness.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
