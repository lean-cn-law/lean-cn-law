# 施行日期：公证法第47条

[English](../../en/topics/administrative/notarization-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/NotarizationCommencement.lean) · [映射分片](../../mapping/administrative/notarization-commencement.md)

《公证法》第47条规定：本法自2006年3月1日起施行。

## 法源与范围

- 《中华人民共和国公证法》（cn_04_047，2017-09-01 修正，2018-01-01 施行）。
- 与既有 `LawyersAndNotarization` / `Notarization` 模块不重复。
- 未纳入：施行日期效力的具体认定。

## 模型核到的边界

- **第47条**：本法自2006年3月1日起施行。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **施行衔接**：与其他法律、规范的衔接。

## 范围与验证

- 模型证明的是第47条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
