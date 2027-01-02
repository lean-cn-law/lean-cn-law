# 乡镇街道、社会团体或其他组织参照设立人民调解委员会：人民调解法第34条

[English](../../en/topics/procedural/people-mediation-establishment-by-reference.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/EstablishmentByReference.lean) · [映射分片](../../mapping/procedural/people-mediation-establishment-by-reference.md)

《人民调解法》第34条规定乡镇、街道、社会团体或其他组织根据需要可以参照本法有关规定设立人民调解委员会，调解民间纠纷。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：设立主体、根据需要、参照设立及调解纠纷的具体认定；“可以”为授权性规范。

## 模型核到的边界

- **第34条**：根据需要参照本法规定设立人民调解委员会 ∧ 调解民间纠纷。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“根据需要”**：需要认定。
2. **“参照本法有关规定”**：参照范围与直接适用的区别。

## 范围与验证

- 模型证明的是第34条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/EstablishmentByReference.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
