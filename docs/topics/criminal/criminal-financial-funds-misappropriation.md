# 金融机构工作人员挪用资金：刑法第185条的构成要件与罪名转致

[English](../../en/topics/criminal/criminal-financial-funds-misappropriation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FinancialFundsMisappropriationCrime.lean) · [映射分片](../../mapping/criminal/criminal-financial-funds-misappropriation.md)

《刑法》第185条规定：商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的工作人员利用职务上的便利，挪用本单位或者客户资金的，依照本法第二百七十二条的规定定罪处罚。国有商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他国有金融机构的工作人员和国有金融机构委派到前款规定中的非国有机构从事公务的人员有前款行为的，依照本法第三百八十四条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十五条。
- 与既有模块不重复。
- 未纳入：“金融机构的工作人员”“利用职务上的便利”“挪用本单位或者客户资金”“委派到非国有机构从事公务的人员”的认定，第272条、第384条的定量标准与量刑。

## 模型核到的边界

- **第185条第一款（构成要件）**：商业银行等金融机构的工作人员 ∧ 利用职务上的便利 ∧ 挪用本单位或者客户资金 → 依照第272条的规定定罪处罚。
- **第185条第二款（构成要件）**：国有金融机构的工作人员和国有金融机构委派到非国有机构从事公务的人员 ∧ 有前款行为 → 依照第384条的规定定罪处罚。

## 算例与边界

- 第一款：三要件均成立 → 转致成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。
- 第二款：二要件均成立 → 转致成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“利用职务上的便利”**：认定标准。
2. **“挪用本单位或者客户资金”**：范围。
3. **“国有金融机构委派到非国有机构从事公务的人员”**：范围。
4. **第272条、第384条的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第185条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialFundsMisappropriationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialFundsMisappropriationCrime.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
