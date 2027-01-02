# 虚报注册资本罪：刑法第158条的构成要件、有期徒刑与罚金比例幅度

[English](../../en/topics/criminal/criminal-false-registered-capital.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseRegisteredCapitalCrime.lean) · [映射分片](../../mapping/criminal/criminal-false-registered-capital.md)

《刑法》第158条规定：申请公司登记使用虚假证明文件或者采取其他欺诈手段虚报注册资本，欺骗公司登记主管部门，取得公司登记，虚报注册资本数额巨大、后果严重或者有其他严重情节的，处三年以下有期徒刑或者拘役，并处或者单处虚报注册资本金额百分之一以上百分之五以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百五十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“虚假证明文件”“其他欺诈手段”“公司登记主管部门”“取得公司登记”“数额巨大、后果严重或者有其他严重情节”的认定，拘役，并处或者单处罚金的选择，第二款单位犯罪，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第158条第一款（构成要件）**：使用虚假证明文件或者采取其他欺诈手段虚报注册资本 ∧ 欺骗公司登记主管部门并取得公司登记 ∧ （虚报注册资本数额巨大、后果严重或者有其他严重情节） → 构成要件成立。
- **第158条有期徒刑幅度**：三年以下 = 6–36 个月。
- **第158条罚金比例幅度**：100 × 罚金 ≥ 虚报注册资本金额 ∧ 100 × 罚金 ≤ 5 × 虚报注册资本金额（1% 至 5%，含两端，以分为单位）。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 有期徒刑：5 个月否定、6 与 36 个月成立、37 个月否定。
- 罚金比例：以虚报注册资本 100,000 元（10,000,000 分）为例，99,999 分（0.99999%）否定、100,000 分（1%）成立、500,000 分（5%）成立、500,001 分（5.00001%）否定。

## 待法学复核的问题

1. **“其他欺诈手段”**：范围。
2. **“数额巨大、后果严重或者有其他严重情节”**：认定标准与司法解释。
3. **第二款单位犯罪**：对单位的罚金与直接责任人员的处理（不在本模型）。
4. **并处或者单处罚金**：选择标准（不在本模型）。

## 范围与验证

- 模型证明的是第158条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseRegisteredCapitalCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseRegisteredCapitalCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
