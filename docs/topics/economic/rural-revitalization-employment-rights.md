# 鼓励进城务工与平等就业保障：乡村振兴促进法第57条

[English](../../en/topics/economic/rural-revitalization-employment-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/EmploymentRights.lean) · [映射分片](../../mapping/economic/rural-revitalization-employment-rights.md)

《乡村振兴促进法》第57条规定各级人民政府及其有关部门鼓励农民进城务工，落实平等就业、同工同酬并保障农民工工资支付和社会保障权益。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：四项要求的具体认定与“依法保障”等概念解释。

## 模型核到的边界

- **第57条**：鼓励农民进城务工 ∧ 全面落实城乡劳动者平等就业、同工同酬 ∧ 依法保障农民工工资支付 ∧ 依法保障农民工社会保障权益。

## 算例与边界

- 四项要求全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“同工同酬”**：是否包含福利待遇及具体计算口径。
2. **“依法保障农民工工资支付和社会保障权益”**：两项是否拆分为独立要求。

## 范围与验证

- 模型证明的是第57条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/EmploymentRights.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
