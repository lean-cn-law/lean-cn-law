# 遗失武器装备罪：刑法第441条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-losing-weapons-equipment.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LosingWeaponsEquipmentCrime.lean) · [映射分片](../../mapping/criminal/criminal-losing-weapons-equipment.md)

《刑法》第441条规定：遗失武器装备，不及时报告或者有其他严重情节的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“武器装备”“遗失”“不及时报告”“其他严重情节”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第441条（构成要件）**：遗失武器装备 ∧ （不及时报告 ∨ 有其他严重情节） → 构成要件成立。
- **第441条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 合取 + 择一：遗失成立时，不及时报告与其他严重情节至少一项成立 → 成立；遗失否定，或两种加重情形均否定 → 否定；遗失成立时，不及时报告未定且其他严重情节成立 → 成立，不及时报告未定且其他严重情节否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“武器装备”**：范围。
2. **“遗失”**：认定标准。
3. **“不及时报告”**：时限与程序。
4. **“其他严重情节”**：认定标准。
5. **与武器装备肇事罪（第436条）等的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第441条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LosingWeaponsEquipmentCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LosingWeaponsEquipmentCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
