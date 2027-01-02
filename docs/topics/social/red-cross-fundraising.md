# 依法募捐与慈善法衔接：红十字会法第19条

[English](../../en/topics/social/red-cross-fundraising.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/Fundraising.lean) · [映射分片](../../mapping/social/red-cross-fundraising.md)

《红十字会法》第19条规定红十字会可以依法进行募捐活动，募捐活动应当符合《中华人民共和国慈善法》的有关规定。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 分句建模，共用第19条完整引文。
- 未纳入：募捐活动、依法进行及符合慈善法规定的具体认定；“可以依法进行”为裁量性规范。

## 模型核到的边界

- **第19条第一句**：红十字会进行募捐活动 ∧ 依法进行。
- **第19条第二句**：进行募捐活动 ∧ 符合《中华人民共和国慈善法》有关规定。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“依法”**：所依法律范围及与慈善法衔接。
2. **“募捐活动”**：公开募捐资格与备案要求。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Fundraising`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Fundraising.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
