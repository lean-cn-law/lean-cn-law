# 组织残疾人、儿童乞讨罪：刑法第262条之一

[English](../../en/topics/criminal/criminal-organizing-begging.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingBeggingCrime.lean) · [映射分片](../../mapping/criminal/criminal-organizing-begging.md)

《刑法》第262条之一规定：以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十二条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“暴力、胁迫手段”“组织乞讨”“残疾人”“情节严重”的认定，残疾人身份要件，宣告刑裁量，拘役。

## 模型核到的边界

- **第262条之一（两档法定刑）**：基本档与情节严重档互斥。
- **第262条之一（年龄要件）**：组织乞讨 ∧ 年龄 < 14 周岁 → 属于“不满十四周岁的未成年人”。
- **第262条之一有期徒刑幅度**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 月数边界：6–36 档 5/6/36/37；36–84 档 35/36/84/85。
- 年龄边界：13 周岁成立、14 周岁否定。

## 待法学复核的问题

1. **“暴力、胁迫手段”**：认定标准。
2. **“组织乞讨”**：行为形式。
3. **“残疾人”**：范围。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第262条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
