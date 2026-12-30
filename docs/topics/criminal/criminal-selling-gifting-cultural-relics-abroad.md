# 非法向外国人出售、赠送珍贵文物罪：刑法第325条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-selling-gifting-cultural-relics-abroad.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingCulturalRelicsAbroadCrime.lean) · [映射分片](../../mapping/criminal/criminal-selling-gifting-cultural-relics-abroad.md)

《刑法》第325条共两款：第1款，违反文物保护法规，将收藏的国家禁止出口的珍贵文物私自出售或者私自赠送给外国人的，处五年以下有期徒刑或者拘役，可以并处罚金。第2款，单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“文物保护法规”“收藏的国家禁止出口的珍贵文物”“私自出售”“私自赠送”“外国人”“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第325条第1款（构成要件）**：违反文物保护法规 ∧ （将收藏的国家禁止出口的珍贵文物私自出售 ∨ 私自赠送给外国人） → 构成要件成立。
- **第325条第1款有期徒刑幅度**：五年以下 = 6–60 个月（拘役与“可以并处罚金”不在本模型）。
- **第325条第2款（单位犯罪）**：单位 ∧ 犯第1款之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依第1款处罚。

## 算例与边界

- 合取 + 择一：不违反文物保护法规 → 否定；违反法规且任一行为成立 → 成立；两种行为均否定 → 否定；违反法规未定而已有行为成立 → 未定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。
- 单位犯罪：单位与犯第1款罪均成立 → 成立；单位非单位或未犯第1款罪 → 否定；有未定 → 未定。

## 待法学复核的问题

1. **“文物保护法规”**：范围（法律、行政法规、部门规章等）。
2. **“收藏的国家禁止出口的珍贵文物”**：文物范围与分级。
3. **“私自出售”“私自赠送”**：是否含变相交易、无偿交付之外的形式。
4. **“外国人”**：自然人、外国单位的界定。

## 范围与验证

- 模型证明的是第325条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingCulturalRelicsAbroadCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingCulturalRelicsAbroadCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
