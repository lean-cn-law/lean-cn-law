# 损害国家主权等权益的应对措施：体育法第120条

[English](../../en/topics/administrative/sports-national-sovereignty-countermeasures.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/NationalSovereigntyCountermeasures.lean) · [映射分片](../../mapping/administrative/sports-national-sovereignty-countermeasures.md)

《体育法》第120条规定：任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严的，中华人民共和国可以根据实际情况采取相应措施。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：损害行为与措施选择的具体认定。

## 模型核到的边界

- **第120条**：外国国家、地区或组织在国际体育运动中损害中国主权、安全、发展利益和尊严 ∧ 中国根据实际情况采取相应措施。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“根据实际情况”**：措施裁量基准。
2. **“损害”**：认定主体与程序。

## 范围与验证

- 模型证明的是第120条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
