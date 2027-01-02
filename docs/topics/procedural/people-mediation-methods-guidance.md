# 调解方式、听取陈述、讲解疏导与提出解决方案：人民调解法第22条

[English](../../en/topics/procedural/people-mediation-methods-guidance.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/MediationMethodsAndGuidance.lean) · [映射分片](../../mapping/procedural/people-mediation-methods-guidance.md)

《人民调解法》第22条规定调解员采取多种方式、听取陈述、讲解法律法规和国家政策、耐心疏导、提出解决方案并帮助当事人自愿达成调解协议。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：调解方式、听取陈述、讲解疏导及方案协议的具体认定。

## 模型核到的边界

- **第22条**：多种方式 ∧ 充分听取陈述 ∧ 讲解政策法规 ∧ 耐心疏导 ∧ 平等协商互谅互让提出方案 ∧ 帮助自愿达成协议。

## 算例与边界

- 六项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“多种方式”**：方式范围与裁量。
2. **“充分听取”**：充分性标准。
3. **“互谅互让”**：判断标准。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationMethodsAndGuidance.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
