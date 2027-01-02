# 国家鼓励支持与地方经费保障、表彰奖励：人民调解法第6条

[English](../../en/topics/procedural/people-mediation-state-support-funding.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/StateSupportAndFunding.lean) · [映射分片](../../mapping/procedural/people-mediation-state-support-funding.md)

《人民调解法》第6条规定国家鼓励和支持人民调解工作，县级以上地方人民政府对所需经费给予必要支持和保障，并对有突出贡献的委员会和调解员按国家规定给予表彰奖励。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：鼓励支持、经费保障及表彰奖励的具体认定。

## 模型核到的边界

- **第一句**：国家鼓励和支持人民调解工作。
- **第二句前段**：县级以上地方人民政府对所需经费给予必要支持和保障。
- **第二句后段**：对有突出贡献的委员会和调解员按国家规定给予表彰奖励。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“必要的支持和保障”**：经费保障标准与方式。
2. **“突出贡献”**：表彰奖励条件。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StateSupportAndFunding.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
