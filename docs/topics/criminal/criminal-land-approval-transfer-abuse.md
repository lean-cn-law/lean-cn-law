# 非法批准征收、征用、占用土地罪、非法低价出让国有土地使用权罪：刑法第410条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-land-approval-transfer-abuse.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LandApprovalTransferAbuseCrime.lean) · [映射分片](../../mapping/criminal/criminal-land-approval-transfer-abuse.md)

《刑法》第410条规定：国家机关工作人员徇私舞弊，违反土地管理法规，滥用职权，非法批准征收、征用、占用土地，或者非法低价出让国有土地使用权，情节严重的，处三年以下有期徒刑或者拘役；致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家机关工作人员”“徇私舞弊”“滥用职权”“土地管理法规”“非法批准征收、征用、占用土地”“非法低价出让国有土地使用权”“情节严重”“特别重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第410条（构成要件）**：国家机关工作人员徇私舞弊、滥用职权 ∧ 违反土地管理法规 ∧ （非法批准征收、征用、占用土地 ∨ 非法低价出让国有土地使用权） ∧ 情节严重 → 构成要件成立。
- **第410条（两档法定刑）**：构成要件成立且未致使特别重大损失 → 基本档；构成要件成立且致使国家或者集体利益遭受特别重大损失 → 加重档；两档互斥。
- **第410条有期徒刑幅度**：基本档三年以下 = 6–36 个月；加重档三年以上七年以下 = 36–84 个月。

## 算例与边界

- 合取 + 择一 + 情节严重：两类行为至少一项成立即可；三个共同条件均成立时，一种行为未定且另一种成立 → 成立，一种行为未定且另一种否定 → 未定；两类行为均否定，或三个共同条件任一否定 → 否定。
- 两档互斥：构成要件成立且特别重大损失未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **“土地管理法规”**：范围。
2. **“非法批准征收、征用、占用土地”**：行为形式与批准权限。
3. **“非法低价出让国有土地使用权”**：低价标准。
4. **“情节严重”“特别重大损失”**：认定标准与数额。
5. **“情节严重”是否属构成要件**：本模型将“情节严重”纳入构成要件，其与第2档“特别重大损失”的关系留待法学复核。

## 范围与验证

- 模型证明的是第410条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LandApprovalTransferAbuseCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LandApprovalTransferAbuseCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
