# 非法植入基因编辑、克隆胚胎罪：刑法第336条之一

[English](../../en/topics/criminal/criminal-gene-edited-embryos.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/GeneEditedEmbryosCrime.lean) · [映射分片](../../mapping/criminal/criminal-gene-edited-embryos.md)

《刑法》第336条之一规定：将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内，情节严重的，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十六条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“基因编辑、克隆的人类胚胎”“植入人体或者动物体内”“动物胚胎植入人体内”“情节严重”“情节特别严重”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第336条之一（构成要件）**：二要件合取。
- **第336条之一（两档法定刑）**：基本档与情节特别严重档互斥。
- **第336条之一有期徒刑幅度**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 月数边界：6–36 档 5/6/36/37；36–84 档 35/36/84/85。

## 待法学复核的问题

1. **“人类胚胎”“动物胚胎”**：范围。
2. **“植入人体或者动物体内”**：行为形式。
3. **“情节严重”“情节特别严重”**：认定标准。
4. **与科研伦理规范的衔接**：留待法学复核。

## 范围与验证

- 模型证明的是第336条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
