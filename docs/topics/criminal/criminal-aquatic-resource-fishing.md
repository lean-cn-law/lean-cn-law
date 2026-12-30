# 非法捕捞水产品罪：刑法第340条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-aquatic-resource-fishing.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean) · [映射分片](../../mapping/criminal/criminal-aquatic-resource-fishing.md)

《刑法》第340条规定：违反保护水产资源法规，在禁渔区、禁渔期或者使用禁用的工具、方法捕捞水产品，情节严重的，处三年以下有期徒刑、拘役、管制或者罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百四十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“保护水产资源法规”“禁渔区”“禁渔期”“禁用的工具、方法”“水产品”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役、管制与罚金的具体适用。

## 模型核到的边界

- **第340条（构成要件）**：违反保护水产资源法规 ∧ （在禁渔区 ∨ 禁渔期 ∨ 使用禁用的工具、方法捕捞水产品） ∧ 情节严重 → 构成要件成立。
- **第340条有期徒刑幅度**：三年以下 = 6–36 个月（拘役、管制与罚金不在本模型）。

## 算例与边界

- 违反法规、至少一种捕捞情形和情节严重均成立，结果为成立。违反法规或情节严重被否定，或者三种捕捞情形均被否定，结果为否定。其余组合未定。例如违反法规成立、情节严重未定时，若三种捕捞情形均被否定，结果仍为否定。若其中一项成立，结果为未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

月数输入只适用于已知拟判月数的第340条有期徒刑。第45条但书涉及的第50条死缓减刑、第69条数罪并罚不进入本项核验。月数未查明时也不应填入 0。例如，已知拟判 5 个月或 37 个月，核验结果为超出范围。

## 待法学复核的问题

1. **“保护水产资源法规”**：范围（法律、行政法规等）。
2. **“禁渔区”“禁渔期”“禁用的工具、方法”**：认定依据与公布形式。
3. **“情节严重”**：认定标准（数量、价值、次数等）。
4. **“或者罚金”**：单处罚金的适用条件。

## 范围与验证

- 模型证明的是第340条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main` 的结果见对应提交的 CI。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean --check-downstream`：生成 31 个候选，本地按默认上限选取 24 个，全部有效且均被拦截。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
