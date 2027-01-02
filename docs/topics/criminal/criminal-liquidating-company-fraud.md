# 妨害清算罪：刑法第162条的构成要件、有期徒刑与罚金幅度

[English](../../en/topics/criminal/criminal-liquidating-company-fraud.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LiquidatingCompanyFraudCrime.lean) · [映射分片](../../mapping/criminal/criminal-liquidating-company-fraud.md)

《刑法》第162条规定：公司、企业进行清算时，隐匿财产，对资产负债表或者财产清单作虚伪记载或者在未清偿债务前分配公司、企业财产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“公司、企业进行清算时”“隐匿财产”“虚伪记载”“未清偿债务前分配”“严重损害债权人或者其他人利益”“直接负责的主管人员和其他直接责任人员”的认定，拘役，并处或者单处罚金的选择，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第162条（构成要件）**：公司、企业进行清算时 ∧ 实施隐匿财产、虚伪记载或者未清偿债务前分配财产的行为 ∧ 严重损害债权人或者其他人利益 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员 → 构成要件成立。
- **第162条有期徒刑幅度**：五年以下 = 6–60 个月。
- **第162条罚金幅度**：2,000,000–20,000,000 分（二万元以上二十万元以下，含本数，1 元 = 100 分）。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 有期徒刑：5 个月否定、6 与 60 个月成立、61 个月否定。
- 罚金：1,999,999 分否定、2,000,000 分成立、20,000,000 分成立、20,000,001 分否定。

## 待法学复核的问题

1. **“隐匿财产”“虚伪记载”“未清偿债务前分配”**：行为方式的具体认定。
2. **“严重损害债权人或者其他人利益”**：认定标准。
3. **“直接负责的主管人员和其他直接责任人员”**：范围。
4. **并处或者单处罚金**：选择标准（不在本模型）。

## 范围与验证

- 模型证明的是第162条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LiquidatingCompanyFraudCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LiquidatingCompanyFraudCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
