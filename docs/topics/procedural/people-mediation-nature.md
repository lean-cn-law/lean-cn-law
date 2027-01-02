# 人民调解委员会的群众性组织性质：人民调解法第7条

[English](../../en/topics/procedural/people-mediation-nature.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/Nature.lean) · [映射分片](../../mapping/procedural/people-mediation-nature.md)

《人民调解法》第7条规定人民调解委员会是依法设立的调解民间纠纷的群众性组织。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 既有 `Organization` 模块以组织类别和行动词汇建模第7条；本模块以 `FactStatus` 三要件补全国覆盖登记。
- 未纳入：依法设立、调解纠纷及群众性组织的具体认定。

## 模型核到的边界

- **第7条**：依法设立 ∧ 调解民间纠纷 ∧ 群众性组织。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“依法设立”**：设立依据与程序。
2. **“群众性组织”**：法律性质与登记。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Nature`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Nature.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
