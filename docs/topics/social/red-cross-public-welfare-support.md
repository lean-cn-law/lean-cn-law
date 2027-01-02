# 对红十字会公益事业的扶持：红十字会法第18条

[English](../../en/topics/social/red-cross-public-welfare-support.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/PublicWelfareSupport.lean) · [映射分片](../../mapping/social/red-cross-public-welfare-support.md)

《红十字会法》第18条规定国家对红十字会兴办的与其宗旨相符的公益事业给予扶持。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 与既有 `RedCrossSociety` 模块不重复。
- 未纳入：公益事业、宗旨相符性及国家扶持的具体认定。

## 模型核到的边界

- **第18条**：红十字会兴办与其宗旨相符的公益事业 ∧ 国家给予扶持。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“与其宗旨相符的公益事业”**：范围与认定。
2. **“扶持”**：税收、场地、资金等具体形式。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PublicWelfareSupport.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
