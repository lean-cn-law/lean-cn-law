# 武器装备肇事罪：刑法第436条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-weapons-equipment-accident.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WeaponsEquipmentAccidentCrime.lean) · [映射分片](../../mapping/criminal/criminal-weapons-equipment-accident.md)

《刑法》第436条规定：违反武器装备使用规定，情节严重，因而发生责任事故，致人重伤、死亡或者造成其他严重后果的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“武器装备使用规定”“情节严重”“责任事故”“重伤、死亡”“其他严重后果”“后果特别严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第436条（构成要件）**：违反武器装备使用规定 ∧ 情节严重 ∧ 因而发生责任事故 ∧ （致人重伤、死亡 ∨ 造成其他严重后果） → 构成要件成立。
- **第436条（两档法定刑）**：构成要件成立且后果未达特别严重 → 基本档；构成要件成立且后果特别严重 → 加重档；两档互斥。
- **第436条有期徒刑幅度**：基本档三年以下 = 6–36 个月；加重档三年以上七年以下 = 36–84 个月。

## 算例与边界

- 合取 + 择一：违反武器装备使用规定、情节严重、发生责任事故均成立时，致人重伤死亡与造成其他严重后果至少一项成立 → 成立；违反规定、情节严重或发生责任事故任一否定，或两种结果均否定 → 否定；三个共同要件均成立时，一种结果未定且另一种成立 → 成立，一种结果未定且另一种否定 → 未定。
- 两档互斥：构成要件成立且特别严重后果未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **“武器装备使用规定”**：范围。
2. **“责任事故”**：认定标准与因果关系。
3. **“重伤、死亡”“其他严重后果”**：认定标准。
4. **“后果特别严重”**：认定标准。
5. **与过失致人重伤、死亡罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第436条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WeaponsEquipmentAccidentCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WeaponsEquipmentAccidentCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
