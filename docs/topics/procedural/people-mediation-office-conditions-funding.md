# 村民委员会、居民委员会和企业事业单位提供办公条件与工作经费：人民调解法第12条

[English](../../en/topics/procedural/people-mediation-office-conditions-funding.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/OfficeConditionsAndFunding.lean) · [映射分片](../../mapping/procedural/people-mediation-office-conditions-funding.md)

《人民调解法》第12条规定村民委员会、居民委员会和企业事业单位应当为人民调解委员会开展工作提供办公条件和必要的工作经费。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：提供主体、办公条件及必要工作经费的具体认定。

## 模型核到的边界

- **第12条**：提供办公条件 ∧ 提供必要工作经费。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“必要的工作经费”**：经费标准。
2. **“企业事业单位”**：覆盖范围。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OfficeConditionsAndFunding.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
