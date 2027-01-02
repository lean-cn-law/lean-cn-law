# 逃避商检罪：刑法第230条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-evading-commodity-inspection.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EvadingCommodityInspectionCrime.lean) · [映射分片](../../mapping/criminal/criminal-evading-commodity-inspection.md)

《刑法》第230条规定：违反进出口商品检验法的规定，逃避商品检验，将必须经商检机构检验的进口商品未报经检验而擅自销售、使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百三十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违反进出口商品检验法的规定”“逃避商品检验”“必须经商检机构检验的进口/出口商品”“擅自销售、使用/擅自出口”“情节严重”的认定，拘役、罚金，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第230条（构成要件）**：违反进出口商品检验法的规定 ∧ 逃避商品检验 ∧ （未经检验擅自销售、使用进口商品或者在出口商品未报经检验合格而擅自出口） ∧ 情节严重 → 构成要件成立。
- **第230条有期徒刑幅度**：三年以下 = 6–36 个月。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“违反进出口商品检验法的规定”**：规范范围。
2. **“逃避商品检验”**：行为形式。
3. **“必须经商检机构检验的商品”**：目录范围。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第230条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EvadingCommodityInspectionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EvadingCommodityInspectionCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
