# 对外体育交往：体育法第14条

[English](../../en/topics/administrative/sports-international-exchanges.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/InternationalExchanges.lean) · [映射分片](../../mapping/administrative/sports-international-exchanges.md)

《体育法》第14条规定：国家鼓励开展对外体育交往，弘扬奥林匹克精神，支持参与国际体育运动。对外体育交往坚持独立自主、平等互利、相互尊重的原则，维护国家主权、安全、发展利益和尊严，遵守中华人民共和国缔结或者参加的国际条约。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各项原则与国际条约义务的具体认定。

## 模型核到的边界

- **第14条**：鼓励开展对外体育交往 ∧ 弘扬奥林匹克精神 ∧ 支持参与国际体育运动 ∧ 坚持独立自主、平等互利、相互尊重的原则 ∧ 维护国家主权、安全、发展利益和尊严 ∧ 遵守中华人民共和国缔结或者参加的国际条约。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“相互尊重”原则**：适用边界。
2. **“缔结或者参加的国际条约”**：条约范围与效力。

## 范围与验证

- 模型证明的是第14条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.InternationalExchanges`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.InternationalExchanges.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
