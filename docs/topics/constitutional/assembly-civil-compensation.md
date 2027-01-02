# 破坏财物或侵害他人身体的赔偿责任：集会游行示威法第32条

[English](../../en/topics/constitutional/assembly-civil-compensation.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/CivilCompensationOnDamages.lean) · [映射分片](../../mapping/constitutional/assembly-civil-compensation.md)

《集会游行示威法》第32条规定在举行集会、游行、示威过程中，破坏公私财物或者侵害他人身体造成伤亡的，除依法可以处罚外，还应当依法承担赔偿责任。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：破坏财物或侵害身体的具体认定及赔偿数额；刑事或行政处罚另依相关法律处理。

## 模型核到的边界

- **第32条**：在举行过程中 ∧ 破坏公私财物或者侵害他人身体造成伤亡 ∧ 依法承担赔偿责任。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“破坏公私财物”**：损失范围与因果关系。
2. **“侵害他人身体造成伤亡”**：人身损害赔偿标准。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CivilCompensationOnDamages.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
