# 调解工作制度、听取群众意见与接受群众监督：人民调解法第11条

[English](../../en/topics/procedural/people-mediation-work-systems-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/WorkSystemsAndSupervision.lean) · [映射分片](../../mapping/procedural/people-mediation-work-systems-supervision.md)

《人民调解法》第11条规定人民调解委员会应当建立健全各项调解工作制度，听取群众意见，接受群众监督。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：工作制度、听取意见及接受监督的具体认定。

## 模型核到的边界

- **第11条**：建立健全工作制度 ∧ 听取群众意见 ∧ 接受群众监督。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“各项调解工作制度”**：制度内容。
2. **“接受群众监督”**：监督形式与后果。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/WorkSystemsAndSupervision.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
