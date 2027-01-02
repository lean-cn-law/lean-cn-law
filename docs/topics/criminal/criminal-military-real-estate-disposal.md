# 擅自出卖、转让军队房地产罪：刑法第442条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-military-real-estate-disposal.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryRealEstateDisposalCrime.lean) · [映射分片](../../mapping/criminal/criminal-military-real-estate-disposal.md)

《刑法》第442条规定：违反规定，擅自出卖、转让军队房地产，情节严重的，对直接责任人员，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“规定”“军队房地产”“擅自出卖”“擅自转让”“情节严重”“情节特别严重”“直接责任人员”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第442条（构成要件）**：违反规定 ∧ （擅自出卖军队房地产 ∨ 擅自转让军队房地产） ∧ 情节严重 → 构成要件成立（处罚对象为直接责任人员）。
- **第442条（两档法定刑）**：构成要件成立且不属情节特别严重 → 基本档；构成要件成立且情节特别严重 → 情节特别严重档；两档互斥。
- **第442条有期徒刑幅度**：基本档三年以下 = 6–36 个月；情节特别严重档三年以上十年以下 = 36–120 个月。

## 算例与边界

- 合取 + 择一：违反规定与情节严重均成立时，出卖与转让至少一项成立 → 成立；违反规定或情节严重否定，或出卖与转让均否定 → 否定；违反规定与情节严重均成立时，一种行为未定且另一种成立 → 成立，一种行为未定且另一种否定 → 未定。
- 两档互斥：构成要件成立且情节特别严重未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–120 档 35 个月否定、36 与 120 个月成立、121 个月否定。

## 待法学复核的问题

1. **“军队房地产”**：范围。
2. **“擅自出卖”“擅自转让”**：行为形式与审批要求。
3. **“情节严重”“情节特别严重”**：认定标准。
4. **“直接责任人员”**：范围。

## 范围与验证

- 模型证明的是第442条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryRealEstateDisposalCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryRealEstateDisposalCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
