# 人民调解的定义：人民调解法第2条

[English](../../en/topics/procedural/people-mediation-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/Definition.lean) · [映射分片](../../mapping/procedural/people-mediation-definition.md)

《人民调解法》第2条规定人民调解是指人民调解委员会通过说服、疏导等方法，促使当事人在平等协商基础上自愿达成调解协议，解决民间纠纷的活动。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：人民调解委员会、方式方法、协商自愿及民间纠纷的具体认定。

## 模型核到的边界

- **第2条**：说服疏导等方法 ∧ 促使当事人在平等协商基础上自愿达成调解协议 ∧ 解决民间纠纷。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“说服、疏导等方法”**：方法范围。
2. **“平等协商基础”**：平等协商认定。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Definition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Definition.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
