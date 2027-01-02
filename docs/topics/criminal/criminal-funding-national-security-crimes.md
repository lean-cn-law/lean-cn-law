# 资助危害国家安全犯罪活动罪：刑法第107条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-funding-national-security-crimes.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FundingNationalSecurityCrimesCrime.lean) · [映射分片](../../mapping/criminal/criminal-funding-national-security-crimes.md)

《刑法》第107条规定：境内外机构、组织或者个人资助实施本章第一百零二条、第一百零三条、第一百零四条、第一百零五条规定之罪的，对直接责任人员，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处五年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零七条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“资助”“实施第102、103、104、105条规定之罪”“直接责任人员”“情节严重”的认定，拘役、管制、剥夺政治权利，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第107条（构成要件）**：资助实施本章第102、103、104、105条规定之罪 ∧ 处罚对象为直接责任人员 → 构成要件成立。
- **第107条（两档法定刑）**：构成要件成立且情节未达严重 → 基本档；构成要件成立且情节严重 → 加重档；两档互斥。
- **第107条有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上有期徒刑依第45条上限十五年为 60–180 个月。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 两档互斥：构成要件成立且情节严重未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“资助”**：行为形式。
2. **“实施第102、103、104、105条规定之罪”**：范围。
3. **“直接责任人员”**：范围。
4. **“情节严重”**：认定标准。
5. **拘役、管制、剥夺政治权利**：不在本模型。

## 范围与验证

- 模型证明的是第107条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FundingNationalSecurityCrimesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FundingNationalSecurityCrimesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
