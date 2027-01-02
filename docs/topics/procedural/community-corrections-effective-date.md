# 施行日期：社区矫正法第63条

[English](../../en/topics/procedural/community-corrections-effective-date.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/EffectiveDate.lean) · [映射分片](../../mapping/procedural/community-corrections-effective-date.md)

《社区矫正法》第63条规定：本法自2020年7月1日起施行。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：过渡适用与溯及力判断。

## 模型核到的边界

- **第63条**：有效公历日期 ≥ 2020-07-01 → 成立；< → 否定；无效日期 → 未决。

## 算例与边界

- 日期边界：2020-06-30 否定、2020-07-01 成立、2026-12-31 成立、2020-02-30 未决。

## 待法学复核的问题

1. **“本法自2020年7月1日起施行”**：与生效前行为的衔接。

## 范围与验证

- 模型证明的是第63条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），无效日期未决。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
