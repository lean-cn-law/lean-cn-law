# 传播性病罪：刑法第360条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-venereal-disease-prostitution.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/VenerealDiseaseProstitutionCrime.lean) · [映射分片](../../mapping/criminal/criminal-venereal-disease-prostitution.md)

《刑法》第360条规定：明知自己患有梅毒、淋病等严重性病卖淫、嫖娼的，处五年以下有期徒刑、拘役或者管制，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“梅毒、淋病等严重性病”“明知”“卖淫”“嫖娼”的认定，自首立功、数罪并罚与宣告刑裁量，拘役、管制与罚金的具体适用。

## 模型核到的边界

- **第360条（构成要件）**：明知自己患有梅毒、淋病等严重性病 ∧ （卖淫 ∨ 嫖娼） → 构成要件成立。
- **第360条有期徒刑幅度**：五年以下 = 6–60 个月（拘役、管制与罚金不在本模型）。

## 算例与边界

- 合取 + 择一：明知患病且卖淫或嫖娼之一成立 → 成立；不明知 → 否定；既未卖淫也未嫖娼 → 否定；明知患病成立而卖淫未定、嫖娼否定 → 未定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **“梅毒、淋病等严重性病”**：严重性病的范围。
2. **“明知”**：认定标准（包括推定明知）。
3. **“卖淫”“嫖娼”**：行为形态与对价要求。
4. **与故意伤害罪（第234条）的竞合**：明知患病仍卖淫嫖娼致他人感染的定性留待法学复核。

## 范围与验证

- 模型证明的是第360条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VenerealDiseaseProstitutionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VenerealDiseaseProstitutionCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
