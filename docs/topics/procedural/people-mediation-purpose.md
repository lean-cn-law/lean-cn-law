# 立法目的：人民调解法第1条

[English](../../en/topics/procedural/people-mediation-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/Purpose.lean) · [映射分片](../../mapping/procedural/people-mediation-purpose.md)

《人民调解法》第1条规定立法目的：完善人民调解制度、规范人民调解活动、及时解决民间纠纷、维护社会和谐稳定。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复。
- 未纳入：四项目的的具体认定。

## 模型核到的边界

- **第1条**：完善制度 ∧ 规范活动 ∧ 及时解决纠纷 ∧ 维护稳定。

## 算例与边界

- 四项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“及时”**：及时性标准。
2. **“社会和谐稳定”**：评价标准。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Purpose.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
