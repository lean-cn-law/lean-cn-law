# 虚假出资、抽逃出资罪：刑法第159条的构成要件、有期徒刑与罚金比例幅度

[English](../../en/topics/criminal/criminal-false-capital-contribution.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseCapitalContributionCrime.lean) · [映射分片](../../mapping/criminal/criminal-false-capital-contribution.md)

《刑法》第159条规定：公司发起人、股东违反公司法的规定未交付货币、实物或者未转移财产权，虚假出资，或者在公司成立后又抽逃其出资，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处虚假出资金额或者抽逃出资金额百分之二以上百分之十以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百五十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违反公司法的规定”“未交付货币、实物或者未转移财产权”“虚假出资”“抽逃出资”“数额巨大、后果严重或者有其他严重情节”的认定，拘役，并处或者单处罚金的选择，第二款单位犯罪，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第159条第一款（构成要件）**：公司发起人、股东 ∧ 实施虚假出资或者抽逃出资行为 ∧ （数额巨大、后果严重或者有其他严重情节） → 构成要件成立。
- **第159条有期徒刑幅度**：五年以下 = 6–60 个月。
- **第159条罚金比例幅度**：100 × 罚金 ≥ 2 × 基数额 ∧ 100 × 罚金 ≤ 10 × 基数额（2% 至 10%，含两端，以分为单位）。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 有期徒刑：5 个月否定、6 与 60 个月成立、61 个月否定。
- 罚金比例：以基数额 100,000 元（10,000,000 分）为例，199,999 分（1.99999%）否定、200,000 分（2%）成立、1,000,000 分（10%）成立、1,000,001 分（10.00001%）否定。

## 待法学复核的问题

1. **“违反公司法的规定”**：与现行公司法（2023 年修订）的衔接。
2. **“虚假出资”“抽逃出资”**：行为形式认定。
3. **“数额巨大、后果严重或者有其他严重情节”**：认定标准与司法解释。
4. **第二款单位犯罪**：不在本模型。

## 范围与验证

- 模型证明的是第159条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseCapitalContributionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseCapitalContributionCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
