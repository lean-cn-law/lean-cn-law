# 民事、治安与刑事责任：体育法第119条

[English](../../en/topics/administrative/sports-legal-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/LegalLiability.lean) · [映射分片](../../mapping/administrative/sports-legal-liability.md)

《体育法》第119条规定：违反本法规定，造成财产损失或者其他损害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：违反本法、损害、违反治安管理行为与构成犯罪的认定。

## 模型核到的边界

- **民事责任分支**：违反本法规定造成财产损失或其他损害 ∧ 依法承担民事责任。
- **治安责任分支**：构成违反治安管理行为 ∧ 公安机关依法给予治安管理处罚。
- **刑事责任分支**：构成犯罪 ∧ 依法追究刑事责任。

## 算例与边界

- 三个独立分支分别核验，不作同时成立合取。

## 待法学复核的问题

1. **“其他损害”**：损害范围。
2. **分支竞合**：同一行为涉及多责任的衔接。

## 范围与验证

- 模型证明的是第119条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.LegalLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LegalLiability.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
