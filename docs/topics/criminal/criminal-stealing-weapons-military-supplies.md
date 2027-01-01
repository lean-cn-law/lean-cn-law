# 盗窃、抢夺武器装备、军用物资罪：刑法第438条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-stealing-weapons-military-supplies.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/StealingWeaponsMilitarySuppliesCrime.lean) · [映射分片](../../mapping/criminal/criminal-stealing-weapons-military-supplies.md)

《刑法》第438条共两款：第1款，盗窃、抢夺武器装备或者军用物资的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。第2款，盗窃、抢夺枪支、弹药、爆炸物的，依照本法第一百二十七条的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：第2款转致条款（依照第127条处罚）；“武器装备”“军用物资”“盗窃、抢夺”“情节严重”“情节特别严重”的认定，拘役、无期徒刑、死刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第438条第1款（构成要件）**：盗窃、抢夺武器装备 ∨ 盗窃、抢夺军用物资 → 构成要件成立。
- **第438条第1款（加重档次）**：构成要件成立 ∧ 情节严重 ∧ 情节特别严重未成立 → 情节严重档；构成要件成立 ∧ 情节严重 ∧ 情节特别严重 → 情节特别严重档；两档互斥。
- **第438条第1款有期徒刑幅度**：基本档五年以下 = 6–60 个月；情节严重档五年以上十年以下 = 60–120 个月；情节特别严重档十年以上有期徒刑依第45条上限十五年为 120–180 个月（无期徒刑、死刑不在本模型）。

## 算例与边界

- 择一要件：任一对象行为成立 → 成立；两种对象均否定 → 否定；一种未定、另一种否定 → 未定；一种未定、另一成立 → 成立。
- 两档互斥：构成要件成立且情节特别严重未定时，两档均为未定；情节严重否定时两档均为否定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–120 档 59 个月否定、60 与 120 个月成立、121 个月否定；120–180 档 119 个月否定、120 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“武器装备”“军用物资”**：范围与区分。
2. **“盗窃、抢夺”**：行为形式。
3. **“情节严重”“情节特别严重”**：认定标准。
4. **第2款与第127条的衔接**：盗窃、抢夺枪支、弹药、爆炸物的转致适用（留待与第127条联合复核）。
5. **无期徒刑、死刑的适用**：不在本模型。

## 范围与验证

- 模型证明的是第438条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingWeaponsMilitarySuppliesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingWeaponsMilitarySuppliesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
