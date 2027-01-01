# 发明创造、发明、实用新型与外观设计定义：专利法第2条

[English](../../en/topics/civil-commercial/patent-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDefinitions.lean) · [映射分片](../../mapping/civil-commercial/patent-definitions.md)

《专利法》第2条分四段界定发明创造范围及发明、实用新型、外观设计三类专利客体。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：具体“新的技术方案”“适于实用”“富有美感并适于工业应用”的判断。

## 模型核到的边界

- **第2条（范围）**：发明属于发明创造 ∧ 实用新型属于发明创造 ∧ 外观设计属于发明创造。
- **第2条（发明）**：针对产品、方法或者其改进 ∧ 提出新的技术方案。
- **第2条（实用新型）**：针对产品形状、构造或其结合 ∧ 提出适于实用的新的技术方案。
- **第2条（外观设计）**：针对产品整体或局部的形状、图案或其结合以及色彩与形状、图案的结合 ∧ 富有美感 ∧ 适于工业应用的新设计。

## 算例与边界

- 范围三项全成立时成立；任一项否定时否定；任一项未定时未定。
- 发明两项、实用新型两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 外观设计三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“新的技术方案”**：与专利法实施细则及审查指南新颖性判断的衔接。
2. **“富有美感”**：主观判断标准及审查口径。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDefinitions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
