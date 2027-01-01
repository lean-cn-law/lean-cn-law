# 投入与资金的部门监督：乡村振兴促进法第72条

[English](../../en/topics/economic/rural-revitalization-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/Supervision.lean) · [映射分片](../../mapping/economic/rural-revitalization-supervision.md)

《乡村振兴促进法》第72条规定县级以上发展改革、财政、农业农村、审计等部门按职责对投入优先保障机制、资金使用和绩效实施监督。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各监督部门职责分工及“绩效等”具体范围。

## 模型核到的边界

- **第72条**：监督优先保障机制落实情况 ∧ 监督乡村振兴资金使用情况 ∧ 监督乡村振兴资金绩效等。

## 算例与边界

- 三类监督对象均受监督时成立；任一类未受监督时否定；任一类未定时未定。

## 待法学复核的问题

1. **“按照各自职责”**：多部门监督职责如何划分及是否存在交叉。
2. **“绩效等”**：绩效监督的范围与标准。

## 范围与验证

- 模型证明的是第72条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.Supervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Supervision.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
