# 非法引进、释放、丢弃外来入侵物种罪：刑法第344条之一

[English](../../en/topics/criminal/criminal-invasive-species.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/InvasiveSpeciesCrime.lean) · [映射分片](../../mapping/criminal/criminal-invasive-species.md)

《刑法》第344条之一规定：违反国家规定，非法引进、释放或者丢弃外来入侵物种，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百四十四条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违反国家规定”“外来入侵物种”“引进、释放或者丢弃”“情节严重”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第344条之一（构成要件）**：违反国家规定 ∧ 非法引进、释放或者丢弃外来入侵物种 ∧ 情节严重 → 构成要件成立。
- **第344条之一有期徒刑幅度**：三年以下 = 6–36 个月。

## 算例与边界

- 三要件合取；月数边界 5/6/36/37。

## 待法学复核的问题

1. **“外来入侵物种”**：名录范围。
2. **“引进、释放或者丢弃”**：行为形式。
3. **“情节严重”**：认定标准。
4. **“违反国家规定”**：规范范围。

## 范围与验证

- 模型证明的是第344条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
