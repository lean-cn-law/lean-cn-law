# 公民私人所有的财产的范围：刑法第92条的四类财产

[English](../../en/topics/criminal/criminal-private-property-scope.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrivatePropertyScopeCrime.lean) · [映射分片](../../mapping/criminal/criminal-private-property-scope.md)

《刑法》第92条规定：本法所称公民私人所有的财产，是指下列财产：（一）公民的合法收入、储蓄、房屋和其他生活资料；（二）依法归个人、家庭所有的生产资料；（三）个体户和私营企业的合法财产；（四）依法归个人所有的股份、股票、债券和其他财产。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十二条。
- 与既有总则模块不重复。
- 未纳入：“合法收入、储蓄、房屋和其他生活资料”“依法归个人、家庭所有的生产资料”“个体户和私营企业的合法财产”“依法归个人所有的股份、股票、债券和其他财产”的认定，具体财产归属的事实判断，第91条公共财产范围。

## 模型核到的边界

- **第92条（私人财产范围）**：属于第（一）至（四）项财产之一 → 属于公民私人所有的财产。

## 算例与边界

- 四类择一：任一成立 → 属于私人财产；四项均否定 → 不属于；一项未定、其余否定 → 未定。

## 待法学复核的问题

1. **“其他生活资料”“其他财产”**：范围。
2. **“个体户和私营企业的合法财产”**：范围。
3. **“依法归个人所有”**：认定标准。

## 范围与验证

- 模型证明的是第92条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrivatePropertyScopeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrivatePropertyScopeCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
