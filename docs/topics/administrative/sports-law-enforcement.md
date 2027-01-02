# 体育执法机制：体育法第107条

[English](../../en/topics/administrative/sports-law-enforcement.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsLawEnforcement.lean) · [映射分片](../../mapping/administrative/sports-law-enforcement.md)

《体育法》第107条规定：县级以上地方人民政府应当建立体育执法机制，为体育执法提供必要保障。体育执法情况应当向社会公布，接受社会监督。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：执法机制、保障、公开与监督的具体认定。

## 模型核到的边界

- **第107条**：建立体育执法机制 ∧ 为体育执法提供必要保障 ∧ 执法情况向社会公布 ∧ 接受社会监督。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“体育执法机制”**：执法主体与权限。
2. **“向社会公布”**：公布范围与方式。

## 范围与验证

- 模型证明的是第107条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsLawEnforcement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsLawEnforcement.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
