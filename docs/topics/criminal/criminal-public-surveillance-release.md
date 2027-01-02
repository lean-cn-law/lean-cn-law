# 管制期满宣布解除管制：刑法第40条的三要件

[English](../../en/topics/criminal/criminal-public-surveillance-release.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceReleaseCrime.lean) · [映射分片](../../mapping/criminal/criminal-public-surveillance-release.md)

《刑法》第40条规定：被判处管制的犯罪分子，管制期满，执行机关应即向本人和其所在单位或者居住地的群众宣布解除管制。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十条。
- 与既有模块不重复。
- 未纳入：“被判处管制的犯罪分子”“管制期满”“执行机关”“所在单位或者居住地的群众”的认定，第38条管制期限与第39条管制期间义务。

## 模型核到的边界

- **第40条（管制期满宣布解除管制）**：被判处管制的犯罪分子 ∧ 管制期满 ∧ 执行机关向本人和其所在单位或者居住地的群众宣布解除管制 → 第40条解除管制的要求获得满足。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“执行机关”**：具体机构与职责。
2. **“所在单位或者居住地的群众”**：范围。
3. **“宣布解除管制”**：形式与程序。
4. **与第38条、第39条的衔接**：留待法学复核。

## 范围与验证

- 模型证明的是第40条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceReleaseCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceReleaseCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
