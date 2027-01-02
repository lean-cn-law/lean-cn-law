# 战时窝藏逃离部队军人罪：刑法第379条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-wartime-harboring-deserter.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarboringDeserterCrime.lean) · [映射分片](../../mapping/criminal/criminal-wartime-harboring-deserter.md)

《刑法》第379条规定：战时明知是逃离部队的军人而为其提供隐蔽处所、财物，情节严重的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百七十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文（含第373条雇用逃离部队军人罪）不重复。
- 未纳入：“战时”“明知”“逃离部队的军人”“隐蔽处所”“财物”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第379条（构成要件）**：明知是逃离部队的军人 ∧ （战时为其提供隐蔽处所 ∨ 提供财物） ∧ 情节严重 → 构成要件成立。
- **第379条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 合取 + 择一：明知且提供隐蔽处所或财物之一且情节严重 → 成立；不明知 → 否定；两种提供行为均否定 → 否定；情节严重否定 → 否定；明知与情节严重均成立时，一种提供行为未定且另一种成立 → 成立；一种提供行为未定且另一种否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“战时”**：起止与认定（与第451条“本章所称战时”的衔接）。
2. **“逃离部队的军人”**：认定标准。
3. **“隐蔽处所”“财物”**：范围。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第379条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeHarboringDeserterCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarboringDeserterCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
