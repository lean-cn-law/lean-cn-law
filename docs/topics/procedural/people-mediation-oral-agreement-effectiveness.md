# 口头调解协议生效时间：人民调解法第30条

[English](../../en/topics/procedural/people-mediation-oral-agreement-effectiveness.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/OralAgreementEffectiveness.lean) · [映射分片](../../mapping/procedural/people-mediation-oral-agreement-effectiveness.md)

《人民调解法》第30条规定口头调解协议自各方当事人达成协议之日起生效。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：口头协议、达成协议之日及生效时点的具体认定。

## 模型核到的边界

- **第30条**：口头调解协议自各方当事人达成协议之日起生效。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“达成协议之日”**：同日成立与部分当事人后签的认定。
2. **“生效”**：对未签当事人的效力。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OralAgreementEffectiveness.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
