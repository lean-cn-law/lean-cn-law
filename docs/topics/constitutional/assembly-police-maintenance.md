# 人民警察维持秩序与保障顺利进行：集会游行示威法第18条

[English](../../en/topics/constitutional/assembly-police-maintenance.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/PoliceMaintenanceAndProtection.lean) · [映射分片](../../mapping/constitutional/assembly-police-maintenance.md)

《集会游行示威法》第18条规定对于依法举行的集会、游行、示威，主管机关应当派出人民警察维持交通秩序和社会秩序，保障其顺利进行。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：依法举行、派出警察、维持秩序与保障顺利进行的认定。

## 模型核到的边界

- **第18条**：依法举行 ∧ 主管机关派出人民警察 ∧ 维持交通和社会秩序 ∧ 保障顺利进行。

## 算例与边界

- 四要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“派出人民警察”**：警力规模与调配。
2. **“维持交通秩序和社会秩序”**：职责边界与责任。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PoliceMaintenanceAndProtection.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
