# 组织未成年人进行违反治安管理活动罪：刑法第262条之二

[English](../../en/topics/criminal/criminal-organizing-minors-violations.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingMinorsViolationsCrime.lean) · [映射分片](../../mapping/criminal/criminal-organizing-minors-violations.md)

《刑法》第262条之二规定：组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十二条之二；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“组织”“盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动”“情节严重”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第262条之二（两档法定刑）**：基本档与情节严重档互斥。
- **第262条之二（年龄要件）**：组织违反治安管理活动 ∧ 年龄 < 18 周岁 → 属于“未成年人”要件。
- **第262条之二有期徒刑幅度**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 月数边界：6–36 档 5/6/36/37；36–84 档 35/36/84/85。
- 年龄边界：17 周岁成立、18 周岁否定。

## 待法学复核的问题

1. **“组织”**：行为形式。
2. **“违反治安管理活动”**：范围。
3. **“情节严重”**：认定标准。
4. **“未成年人”**：是否按未满十八周岁理解。

## 范围与验证

- 模型证明的是第262条之二所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingMinorsViolationsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingMinorsViolationsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
