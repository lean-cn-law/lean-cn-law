# 战时残害居民、掠夺居民财物罪：刑法第446条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-wartime-harming-residents.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarmingResidentsCrime.lean) · [映射分片](../../mapping/criminal/criminal-wartime-harming-residents.md)

《刑法》第446条规定：战时在军事行动地区，残害无辜居民或者掠夺无辜居民财物的，处五年以下有期徒刑；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“战时”“军事行动地区”“无辜居民”“残害”“掠夺”“情节严重”“情节特别严重”的认定，无期徒刑、死刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第446条（构成要件）**：战时在军事行动地区 ∧ （残害无辜居民 ∨ 掠夺无辜居民财物） → 构成要件成立。
- **第446条（加重档次）**：构成要件成立 ∧ 情节严重 ∧ 情节特别严重未成立 → 情节严重档；构成要件成立 ∧ 情节严重 ∧ 情节特别严重 → 情节特别严重档；两档互斥。
- **第446条有期徒刑幅度**：基本档五年以下 = 6–60 个月；情节严重档五年以上十年以下 = 60–120 个月；情节特别严重档十年以上有期徒刑依第45条上限十五年为 120–180 个月（无期徒刑、死刑不在本模型）。

## 算例与边界

- 合取 + 择一：战时在军事行动地区成立时，残害无辜居民与掠夺无辜居民财物至少一项成立 → 成立；战时在军事行动地区否定，或两种行为均否定 → 否定；战时在军事行动地区成立时，一种行为未定且另一种成立 → 成立，一种行为未定且另一种否定 → 未定。
- 两档互斥：构成要件成立且情节特别严重未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–120 档 59 个月否定、60 与 120 个月成立、121 个月否定；120–180 档 119 个月否定、120 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“军事行动地区”**：范围。
2. **“无辜居民”**：范围。
3. **“残害”“掠夺”**：行为形式。
4. **“情节严重”“情节特别严重”**：认定标准。
5. **无期徒刑、死刑的适用**：不在本模型。

## 范围与验证

- 模型证明的是第446条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeHarmingResidentsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarmingResidentsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
