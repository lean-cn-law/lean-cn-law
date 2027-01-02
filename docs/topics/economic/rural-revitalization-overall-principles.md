# 指导思想与五项原则：乡村振兴促进法第4条

[English](../../en/topics/economic/rural-revitalization-overall-principles.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/OverallPrinciples.lean) · [映射分片](../../mapping/economic/rural-revitalization-overall-principles.md)

《乡村振兴促进法》第4条规定全面实施乡村振兴战略的指导思想与五项原则。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：指导思想与五项原则的具体认定；“优先考虑、优先满足、优先保障、优先安排”等具体要求。

## 模型核到的边界

- **第4条（指导思想）**：坚持党的领导 ∧ 贯彻新发展理念 ∧ 走中国特色社会主义乡村振兴道路 ∧ 促进共同富裕。
- **第4条（五项原则）**：农业农村优先发展 ∧ 农民主体地位 ∧ 人与自然和谐共生 ∧ 改革创新 ∧ 因地制宜、规划先行、循序渐进。

## 算例与边界

- 四项指导思想全成立时成立；任一项否定时否定；任一项未定时未定。
- 五项原则全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“新发展理念”五项内容**（创新、协调、绿色、开放、共享）是否逐项拆分认定。
2. **“因地制宜、规划先行、循序渐进”** 三项要求是否独立成立要件。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/OverallPrinciples.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
