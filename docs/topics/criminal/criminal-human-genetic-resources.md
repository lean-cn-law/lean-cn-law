# 非法采集人类遗传资源、走私人类遗传资源材料罪：刑法第334条之一

[English](../../en/topics/criminal/criminal-human-genetic-resources.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/HumanGeneticResourcesCrime.lean) · [映射分片](../../mapping/criminal/criminal-human-genetic-resources.md)

《刑法》第334条之一规定：违反国家有关规定，非法采集我国人类遗传资源或者非法运送、邮寄、携带我国人类遗传资源材料出境，危害公众健康或者社会公共利益，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十四条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违反国家有关规定”“采集我国人类遗传资源或者运送、邮寄、携带我国人类遗传资源材料出境”“危害公众健康或者社会公共利益”“情节严重”“情节特别严重”的认定与宣告刑裁量，拘役、管制。

## 模型核到的边界

- **第334条之一（构成要件）**：四要件合取。
- **第334条之一（两档法定刑）**：基本档与情节特别严重档互斥。
- **第334条之一有期徒刑幅度**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 月数边界：6–36 档 5/6/36/37；36–84 档 35/36/84/85。

## 待法学复核的问题

1. **“人类遗传资源”及“材料”**：范围。
2. **“违反国家有关规定”**：规范范围。
3. **“危害公众健康或者社会公共利益”**：认定。
4. **“情节严重”“情节特别严重”**：认定标准。

## 范围与验证

- 模型证明的是第334条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
