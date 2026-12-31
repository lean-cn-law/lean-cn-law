# 为境外窃取、刺探、收买、非法提供商业秘密罪：刑法第219条之一

[English](../../en/topics/criminal/criminal-overseas-trade-secrets.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/OverseasTradeSecretsCrime.lean) · [映射分片](../../mapping/criminal/criminal-overseas-trade-secrets.md)

《刑法》第219条之一规定：为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密的，处五年以下有期徒刑，并处或者单处罚金；情节严重的，处五年以上有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十九条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“境外的机构、组织、人员”“窃取、刺探、收买、非法提供”“商业秘密”“情节严重”的认定与宣告刑裁量。

## 模型核到的边界

- **第219条之一（两档法定刑）**：基本档与情节严重档互斥。
- **第219条之一有期徒刑幅度**：基本档 6–60 个月；加重档 60–180 个月。

## 算例与边界

- 月数边界：6–60 档 5/6/60/61；60–180 档 59/60/180/181。

## 待法学复核的问题

1. **“境外的机构、组织、人员”**：范围。
2. **“窃取、刺探、收买、非法提供”**：行为形式。
3. **“商业秘密”**：范围。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第219条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
