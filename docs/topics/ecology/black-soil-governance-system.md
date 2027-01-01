# 黑土地保护工作领导与协调机制：黑土地保护法第6条

[English](../../en/topics/ecology/black-soil-governance-system.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/GovernanceSystem.lean) · [映射分片](../../mapping/ecology/black-soil-governance-system.md)

《黑土地保护法》第6条分三款规定国务院和四省区领导统筹与责任、县级以上地方政府协调机制及乡镇政府协助推广督促职责。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：领导协调、责任落实及推广督促的具体认定。

## 模型核到的边界

- **第6条第1款**：加强领导、组织、协调、监督管理并统筹政策 ∧ 四省区对本行政区域黑土地数量、质量、生态环境负责。
- **第6条第2款**：建立协调机制 ∧ 加强协调指导 ∧ 明确工作责任 ∧ 推动落实。
- **第6条第3款**：乡镇政府协助组织实施 ∧ 推广适宜措施 ∧ 督促履行义务。

## 算例与边界

- 各款所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款四省区范围**：黑龙江、吉林、辽宁、内蒙古具体区域及责任边界。
2. **第2款“等有关部门”**：协调机制成员单位范围与牵头部门。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.GovernanceSystem`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/GovernanceSystem.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
