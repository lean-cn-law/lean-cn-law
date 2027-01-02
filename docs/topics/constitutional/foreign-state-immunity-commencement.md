# 施行日期：外国国家豁免法第23条

[English](../../en/topics/constitutional/foreign-state-immunity-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/Commencement.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-commencement.md)

《外国国家豁免法》第23条规定：本法自2024年1月1日起施行。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：施行日期效力的具体认定。

## 模型核到的边界

- **第23条**：本法自2024年1月1日起施行。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **施行衔接**：与其他法律、国际条约的衔接。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/Commencement.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
