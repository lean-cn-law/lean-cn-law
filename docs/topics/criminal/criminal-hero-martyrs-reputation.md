# 侵害英雄烈士名誉、荣誉罪：刑法第299条之一

[English](../../en/topics/criminal/criminal-hero-martyrs-reputation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/HeroMartyrsReputationCrime.lean) · [映射分片](../../mapping/criminal/criminal-hero-martyrs-reputation.md)

《刑法》第299条之一规定：侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉，损害社会公共利益，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十九条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉”“英雄烈士”“损害社会公共利益”“情节严重”的认定与宣告刑裁量，拘役、管制、剥夺政治权利。

## 模型核到的边界

- **第299条之一（构成要件）**：侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉 ∧ 损害社会公共利益 ∧ 情节严重 → 构成要件成立。
- **第299条之一有期徒刑幅度**：三年以下 = 6–36 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“英雄烈士”**：范围。
2. **“侮辱、诽谤或者以其他方式侵害”**：行为形式。
3. **“损害社会公共利益”**：认定。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第299条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
