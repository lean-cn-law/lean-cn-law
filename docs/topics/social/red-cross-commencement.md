# 施行日期：红十字会法第30条

[English](../../en/topics/social/red-cross-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/Commencement.lean) · [映射分片](../../mapping/social/red-cross-commencement.md)

《红十字会法》第30条规定：本法自2017年5月8日起施行。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 与既有 `RedCrossSociety` 模块不重复。
- 未纳入：施行日期之外的具体施行效果。

## 模型核到的边界

- **第30条**：施行日期为有效的 2017 年 5 月 8 日 ∧ 本法自该日起施行。

## 算例与边界

- 2017-05-08 且施行事实成立时成立；2017-05-09、2017-05-07、2018-05-08 或施行事实否定时否定；施行事实未定时未定。

## 待法学复核的问题

1. **“2017年5月8日起施行”**：与修订前法律及配套规定时间效力的衔接。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Commencement.lean --check-downstream`：生成 15 个候选（15 有效、0 无效），拦截 15/15，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
