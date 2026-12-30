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

- 三要件合取 + 择一行为：违反法规、任一捕捞情形与情节严重均具备 → 成立；违反法规或情节严重否定 → 否定；违反法规成立但禁渔区、禁渔期与禁用工具方法均否定 → 否定；违反法规成立、情节严重未定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“保护水产资源法规”**：范围（法律、行政法规等）。
2. **“禁渔区”“禁渔期”“禁用的工具、方法”**：认定依据与公布形式。
3. **“情节严重”**：认定标准（数量、价值、次数等）。
4. **“或者罚金”**：单处罚金的适用条件。

## 范围与验证

- 模型证明的是第340条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
