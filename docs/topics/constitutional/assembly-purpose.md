# 立法目的与宪法依据：集会游行示威法第1条

[English](../../en/topics/constitutional/assembly-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/Purpose.lean) · [映射分片](../../mapping/constitutional/assembly-purpose.md)

《集会游行示威法》第1条规定：为了保障公民依法行使集会、游行、示威的权利，维护社会安定和公共秩序，根据宪法，制定本法。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：权利保障、社会安定与公共秩序及宪法依据的具体认定。

## 模型核到的边界

- **第1条**：保障公民依法行使集会、游行、示威权利 ∧ 维护社会安定和公共秩序 ∧ 根据宪法。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“社会安定和公共秩序”**：与权利保障的平衡。
2. **“根据宪法”**：与宪法相关条款的对应。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Purpose.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
