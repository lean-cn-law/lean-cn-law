# 调解协议法律约束力与履行监督：人民调解法第31条

[English](../../en/topics/procedural/people-mediation-binding-force-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/AgreementBindingForceAndSupervision.lean) · [映射分片](../../mapping/procedural/people-mediation-binding-force-supervision.md)

《人民调解法》第31条规定调解协议具有法律约束力，当事人应当按约履行；人民调解委员会应当监督履行并督促履行义务。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：约束力、按约履行、监督及督促的具体认定。

## 模型核到的边界

- **第31条第1款**：协议具有法律约束力 ∧ 当事人按约履行。
- **第31条第2款**：委员会监督履行情况 ∧ 督促当事人履行约定义务。

## 算例与边界

- 各款两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“法律约束力”**：与合同效力的关系。
2. **“督促”**：督促方式与效果。

## 范围与验证

- 模型证明的是第31条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementBindingForceAndSupervision.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
