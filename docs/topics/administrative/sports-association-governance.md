# 单项体育协会的治理与自律：体育法第67条

[English](../../en/topics/administrative/sports-association-governance.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AssociationGovernance.lean) · [映射分片](../../mapping/administrative/sports-association-governance.md)

《体育法》第67条规定：单项体育协会应当接受体育行政部门的指导和监管，健全内部治理机制，制定行业规则，加强行业自律。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：指导监管、内部治理、行业规则与自律的具体认定。

## 模型核到的边界

- **第67条**：接受体育行政部门指导和监管 ∧ 健全内部治理机制 ∧ 制定行业规则 ∧ 加强行业自律。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“指导和监管”**：行政监管与协会自治边界。
2. **“行业自律”**：自律规范效力与惩戒。

## 范围与验证

- 模型证明的是第67条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AssociationGovernance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AssociationGovernance.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
