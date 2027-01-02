# 隐匿、故意销毁会计凭证、会计帐簿、财务会计报告罪：刑法第162条之一

[English](../../en/topics/criminal/criminal-accounting-documents.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AccountingDocumentsCrime.lean) · [映射分片](../../mapping/criminal/criminal-accounting-documents.md)

《刑法》第162条之一规定：隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十二条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“隐匿或者故意销毁”“依法应当保存的会计凭证、会计帐簿、财务会计报告”“情节严重”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第162条之一第一款**：二要件合取；有期徒刑幅度 6–60 个月；罚金幅度 20,000–200,000 元。
- **第162条之一第二款**：单位犯罪的适用。

## 算例与边界

- 月数边界：5/6/60/61；罚金边界：19,999/20,000/200,000/200,001。

## 待法学复核的问题

1. **“隐匿或者故意销毁”**：行为形式。
2. **“情节严重”**：认定标准。
3. **“依法应当保存的会计凭证、会计帐簿、财务会计报告”**：范围。
4. **“直接负责的主管人员和其他直接责任人员”**：范围。

## 范围与验证

- 模型证明的是第162条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
