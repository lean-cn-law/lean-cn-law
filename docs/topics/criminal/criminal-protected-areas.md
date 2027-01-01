# 破坏自然保护地罪：刑法第342条之一

[English](../../en/topics/criminal/criminal-protected-areas.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProtectedAreasCrime.lean) · [映射分片](../../mapping/criminal/criminal-protected-areas.md)

《刑法》第342条之一规定：违反自然保护地管理法规，在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物，造成严重后果或者有其他恶劣情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金。有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百四十二条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违反自然保护地管理法规”“国家公园、国家级自然保护区”“开垦、开发活动或者修建建筑物”“造成严重后果或者有其他恶劣情节”“处罚较重”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第342条之一第一款（构成要件）**：三要件合取。
- **第342条之一第一款有期徒刑幅度**：五年以下 = 6–60 个月。
- **第342条之一第二款（竞合从一重）**：有前款行为 ∧ 同时构成其他犯罪 → 依照处罚较重的规定定罪处罚。

## 算例与边界

- 三要件合取；月数边界 5/6/60/61；竞合二要件合取。

## 待法学复核的问题

1. **“国家公园、国家级自然保护区”**：范围。
2. **“开垦、开发活动或者修建建筑物”**：行为形式。
3. **“造成严重后果或者有其他恶劣情节”**：认定标准。
4. **“处罚较重”的比较方法**：留待法学复核。

## 范围与验证

- 模型证明的是第342条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
