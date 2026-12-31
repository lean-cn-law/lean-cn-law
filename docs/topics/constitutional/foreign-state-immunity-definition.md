# 外国国家的定义：外国国家豁免法第2条

[English](../../en/topics/constitutional/foreign-state-immunity-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/ForeignStateDefinition.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-definition.md)

《外国国家豁免法》第2条规定：本法所称的外国国家包括：（一）外国主权国家；（二）外国主权国家的国家机关或者组成部分；（三）外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：三项外延的具体认定。

## 模型核到的边界

- **第2条**：外国主权国家 ∨ 其国家机关或组成部分 ∨ 其授权行使主权权力且基于授权从事活动的组织或个人。

## 算例与边界

- 三项择一成立即成立；三项均否定才否定；有未定则未定。

## 待法学复核的问题

1. **“国家机关或者组成部分”**：与独立实体的区分。
2. **“授权行使主权权力”**：授权认定标准。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/ForeignStateDefinition.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
