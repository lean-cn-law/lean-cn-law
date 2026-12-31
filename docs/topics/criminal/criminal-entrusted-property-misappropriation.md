# 背信运用受托财产罪、违法运用资金罪：刑法第185条之一

[English](../../en/topics/criminal/criminal-entrusted-property-misappropriation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EntrustedPropertyMisappropriationCrime.lean) · [映射分片](../../mapping/criminal/criminal-entrusted-property-misappropriation.md)

《刑法》第185条之一规定：商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十五条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违背受托义务”“擅自运用”“情节严重”“情节特别严重”“违反国家规定运用资金”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，单位罚金与拘役。

## 模型核到的边界

- **第185条之一第一款**：三要件构成要件；两档法定刑（互斥）；有期徒刑幅度 6–36、36–120 个月；罚金幅度 30,000–300,000、50,000–500,000 元。
- **第185条之一第二款**：二要件构成要件。

## 算例与边界

- 月数边界：6–36 档 5/6/36/37；36–120 档 35/36/120/121。
- 罚金边界：29,999/30,000/300,000/300,001；49,999/50,000/500,000/500,001。

## 待法学复核的问题

1. **“违背受托义务”“擅自运用”**：认定标准。
2. **“情节严重”“情节特别严重”**：认定标准。
3. **“违反国家规定运用资金”**：适用范围。
4. **单位罚金与个人罚金的衔接**：留待法学复核。

## 范围与验证

- 模型证明的是第185条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
