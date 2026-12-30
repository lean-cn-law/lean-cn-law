# 冒充军人招摇撞骗罪：刑法第372条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-impersonating-military-swindle.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonatingMilitarySwindleCrime.lean) · [映射分片](../../mapping/criminal/criminal-impersonating-military-swindle.md)

《刑法》第372条规定：冒充军人招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百七十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 第372条已有 [`art372ImpersonationModel`](../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean)。联合定理 `art368_and_art372_tiers_iff` 登记在[覆盖分片](../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json)的第368条名下。既有模型给出整句量刑带，基本档 0–36 个月含拘役、管制或单处剥夺政治权利，情节严重档 36–120 个月。本模块用三值分别核验两档是否适用，只对有期徒刑核验月数，基本档 6–36 个月，情节严重档 36–120 个月。构成要件成立而情节严重未定时，既有模型选基本档，本模块两档均未定。
- 未纳入：“军人”“冒充”“招摇撞骗”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役、管制、剥夺政治权利的具体适用。

## 模型核到的边界

- **第372条（构成要件）**：冒充军人 ∧ 招摇撞骗 → 构成要件成立。
- **第372条（两档法定刑）**：构成要件成立且不属情节严重 → 基本档；构成要件成立且情节严重 → 情节严重档；两档互斥。
- **第372条有期徒刑幅度**：基本档三年以下 = 6–36 个月；情节严重档三年以上十年以下 = 36–120 个月。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；没有否定且至少一项未定 → 未定；两要件均成立 → 成立。
- 两档互斥：构成要件成立且情节严重未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–120 档 35 个月否定、36 与 120 个月成立、121 个月否定。

## 待法学复核的问题

1. **“军人”**：范围（现役军人、武警等）。
2. **“冒充”**：行为形式（假冒身份、伪造证件、穿戴军服等）。
3. **“招摇撞骗”**：是否要求骗取财物或其他利益。
4. **“情节严重”**：认定标准。
5. **与诈骗罪的竞合**：第266条诈骗罪与本条的竞合关系留待法学复核。
6. **与第279条的分界**。仅冒充军人时，是否同时满足[第279条](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean)“冒充国家机关工作人员”的要件？两条均满足时，第372条是否作为特别规定优先适用，留待法学复核。

## 范围与验证

- 模型证明的是第372条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonatingMilitarySwindleCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonatingMilitarySwindleCrime.lean --check-downstream`：本地按默认上限选取 24 个变异，全部有效且均被拦截。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
