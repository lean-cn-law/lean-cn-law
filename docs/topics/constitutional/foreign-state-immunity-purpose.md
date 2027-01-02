# 立法目的：外国国家豁免法第1条

[English](../../en/topics/constitutional/foreign-state-immunity-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/Purpose.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-purpose.md)

《外国国家豁免法》第1条规定：为了健全外国国家豁免制度，明确中华人民共和国的法院对涉及外国国家及其财产民事案件的管辖，保护当事人合法权益，维护国家主权平等，促进对外友好交往，根据宪法，制定本法。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：六项目的的具体认定。

## 模型核到的边界

- **第1条**：健全豁免制度 ∧ 明确涉外民事案件管辖 ∧ 保护当事人权益 ∧ 维护国家主权平等 ∧ 促进对外友好交往 ∧ 根据宪法。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“国家主权平等”**：与豁免例外关系。
2. **“对外友好交往”**：外交与司法互动。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/Purpose.lean --check-downstream`：生成 21 个候选（21 有效、0 无效），拦截 21/21，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
