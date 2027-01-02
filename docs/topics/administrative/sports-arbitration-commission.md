# 体育仲裁委员会的设立、组成与仲裁员名册：体育法第93条

[English](../../en/topics/administrative/sports-arbitration-commission.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ArbitrationCommission.lean) · [映射分片](../../mapping/administrative/sports-arbitration-commission.md)

《体育法》第93条规定：国务院体育行政部门依照本法组织设立体育仲裁委员会，制定体育仲裁规则。体育仲裁委员会由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成，其组成人数应当是单数。体育仲裁委员会应当设仲裁员名册。仲裁员具体条件由体育仲裁规则规定。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：设立、规则制定、委员会组成、人数单数、名册与仲裁员条件的具体认定。

## 模型核到的边界

- **第93条**：国务院体育行政部门组织设立委员会 ∧ 制定仲裁规则 ∧ 委员会由指定代表及专家组成 ∧ 人数为单数 ∧ 设仲裁员名册 ∧ 仲裁员条件由规则规定。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“组成人数应当是单数”**：人数构成的刚性要求与委员会规模。
2. **“仲裁员具体条件”**：规则授权范围。

## 范围与验证

- 模型证明的是第93条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationCommission.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
