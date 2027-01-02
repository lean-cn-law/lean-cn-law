# 国际红十字和红新月运动基本原则、日内瓦公约及附加议定书的定义：红十字会法第29条

[English](../../en/topics/social/red-cross-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/Definitions.lean) · [映射分片](../../mapping/social/red-cross-definitions.md)

《红十字会法》第29条界定“国际红十字和红新月运动确立的基本原则”、“日内瓦公约”与日内瓦公约“附加议定书”的范围。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 分款建模，彼此不重复。
- 未纳入：会议文件、四项公约及两个附加议定书具体列举的认定。

## 模型核到的边界

- **第29条第1款**：1986年运动章程 ∧ 人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则。
- **第29条第2款**：中国批准的1949年8月12日日内瓦四公约 ∧ 所列四项公约。
- **第29条第3款**：中国加入的1977年6月8日附加议定书 ∧ 所列国际性与非国际性武装冲突两个附加议定书。

## 算例与边界

- 各款两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“七项基本原则”**：各项原则的官方中文表述与解释。
2. **“日内瓦公约”**：批准文书与适用范围。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Definitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Definitions.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
