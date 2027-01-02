# 违规出具金融票证罪：刑法第188条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-illegal-financial-certificates.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialCertificatesCrime.lean) · [映射分片](../../mapping/criminal/criminal-illegal-financial-certificates.md)

《刑法》第188条规定：银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“银行或者其他金融机构的工作人员”“违反规定”“信用证或者其他保函、票据、存单、资信证明”“情节严重”“情节特别严重”的认定，拘役，第二款单位犯罪，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第188条第一款（构成要件）**：银行或者其他金融机构的工作人员 ∧ 违反规定为他人出具信用证或者其他保函、票据、存单、资信证明 ∧ 情节严重 → 构成要件成立。
- **第188条第一款（两档法定刑）**：构成要件成立且情节未达特别严重 → 基本档；构成要件成立且情节特别严重 → 加重档；两档互斥。
- **第188条有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上有期徒刑依第45条上限十五年为 60–180 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且情节特别严重未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“违反规定”**：所指规定范围。
2. **“信用证或者其他保函、票据、存单、资信证明”**：票证类别范围。
3. **“情节严重”“情节特别严重”**：认定标准。
4. **第二款单位犯罪**：不在本模型。

## 范围与验证

- 模型证明的是第188条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialCertificatesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialCertificatesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
