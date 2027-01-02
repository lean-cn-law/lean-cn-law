# 体育仲裁制度：体育法第91条

[English](../../en/topics/administrative/sports-arbitration.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsArbitration.lean) · [映射分片](../../mapping/administrative/sports-arbitration.md)

《体育法》第91条规定：国家建立体育仲裁制度，及时、公正解决体育纠纷，保护当事人的合法权益。体育仲裁依法独立进行，不受行政机关、社会组织和个人的干涉。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：仲裁制度、纠纷解决、权益保护与仲裁独立性的具体认定。

## 模型核到的边界

- **第91条**：建立体育仲裁制度 ∧ 及时、公正解决体育纠纷 ∧ 保护当事人合法权益 ∧ 体育仲裁依法独立进行 ∧ 不受行政机关、社会组织和个人的干涉。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“体育纠纷”**：受案范围。
2. **“不受干涉”**：认定标准与救济。

## 范围与验证

- 模型证明的是第91条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsArbitration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsArbitration.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
