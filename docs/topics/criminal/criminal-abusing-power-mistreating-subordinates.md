# 虐待部属罪：刑法第443条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-abusing-power-mistreating-subordinates.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerMistreatingSubordinatesCrime.lean) · [映射分片](../../mapping/criminal/criminal-abusing-power-mistreating-subordinates.md)

《刑法》第443条规定：滥用职权，虐待部属，情节恶劣，致人重伤或者造成其他严重后果的，处五年以下有期徒刑或者拘役；致人死亡的，处五年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“滥用职权”“虐待部属”“情节恶劣”“重伤”“其他严重后果”“死亡”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第443条（构成要件）**：滥用职权，虐待部属 ∧ 情节恶劣 ∧ （致人重伤 ∨ 造成其他严重后果） → 构成要件成立。
- **第443条（两档法定刑）**：构成要件成立且未致人死亡 → 基本档；构成要件成立且致人死亡 → 加重档；两档互斥。
- **第443条有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上有期徒刑依第45条上限十五年为 60–180 个月。

## 算例与边界

- 合取 + 择一：滥用职权、虐待部属与情节恶劣均成立时，致人重伤与造成其他严重后果至少一项成立 → 成立；前两项任一否定，或两种结果均否定 → 否定；前两项均成立时，一种结果未定且另一种成立 → 成立，一种结果未定且另一种否定 → 未定。
- 两档互斥：构成要件成立且死亡未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“滥用职权”“虐待部属”**：行为形式与部属范围。
2. **“情节恶劣”**：认定标准。
3. **“重伤”“其他严重后果”**：认定标准。
4. **“致人死亡”**：认定标准与因果关系。
5. **与故意伤害罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第443条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerMistreatingSubordinatesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerMistreatingSubordinatesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
