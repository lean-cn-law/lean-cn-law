# 战时造谣惑众、动摇军心罪：刑法第433条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-wartime-rumor-morale.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRumorMoraleCrime.lean) · [映射分片](../../mapping/criminal/criminal-wartime-rumor-morale.md)

《刑法》第433条规定：战时造谣惑众，动摇军心的，处三年以下有期徒刑；情节严重的，处三年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“战时”“造谣惑众”“动摇军心”“情节严重”“情节特别严重”的认定，无期徒刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第433条（构成要件）**：战时造谣惑众 ∧ 动摇军心 → 构成要件成立。
- **第433条（加重档次）**：构成要件成立 ∧ 情节严重 ∧ 情节特别严重未成立 → 情节严重档；构成要件成立 ∧ 情节严重 ∧ 情节特别严重 → 情节特别严重档；两档互斥。
- **第433条有期徒刑幅度**：基本档三年以下 = 6–36 个月；情节严重档三年以上十年以下 = 36–120 个月；情节特别严重档十年以上有期徒刑依第45条上限十五年为 120–180 个月（无期徒刑不在本模型）。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 两档互斥：构成要件成立且情节特别严重未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–120 档 35 个月否定、36 与 120 个月成立、121 个月否定；120–180 档 119 个月否定、120 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“战时”**：与第451条“本章所称战时”的衔接。
2. **“造谣惑众”“动摇军心”**：认定标准。
3. **“情节严重”“情节特别严重”**：认定标准。
4. **与第378条（战时造谣惑众罪）的界限**：留待法学复核。
5. **无期徒刑的适用**：不在本模型。

## 范围与验证

- 模型证明的是第433条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRumorMoraleCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRumorMoraleCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
