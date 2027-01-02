# 红十字会财产的主要来源：红十字会法第17条

[English](../../en/topics/social/red-cross-property-sources.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/PropertySources.lean) · [映射分片](../../mapping/social/red-cross-property-sources.md)

《红十字会法》第17条列举红十字会财产的五项主要来源：会员缴纳的会费；境内外组织和个人捐赠的款物；动产和不动产的收入；人民政府的拨款；其他合法收入。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 与既有 `RedCrossSociety` 模块不重复。
- 未纳入：各项收入性质与来源的具体认定。

## 模型核到的边界

- **第17条**：五项来源之一成立即成立；五项均否定时否定。

## 算例与边界

- 任一项成立即成立；五项均否定时否定；部分未定且无成立时未定。

## 待法学复核的问题

1. **“其他合法收入”**：兜底范围。
2. **“境内外组织和个人捐赠的款物”**：受赠程序与用途限制。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.PropertySources`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PropertySources.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
