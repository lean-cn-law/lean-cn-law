# 国际条约与本法不同规定的适用：外国国家豁免法第22条

[English](../../en/topics/constitutional/foreign-state-immunity-treaty-conflict.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/TreatyConflictRules.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-treaty-conflict.md)

《外国国家豁免法》第22条规定：中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用该国际条约的规定，但中华人民共和国声明保留的条款除外。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：条约不同规定、条约适用与声明保留除外情形的具体认定。

## 模型核到的边界

- **第22条**：条约同本法有不同规定 ∧ 适用条约规定 ∧ 不属于中国声明保留条款。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“不同规定”**：冲突判断标准。
2. **“声明保留的条款”**：保留范围与效力。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/TreatyConflictRules.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
