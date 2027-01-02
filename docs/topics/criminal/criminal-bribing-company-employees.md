# 对非国家工作人员行贿罪：刑法第164条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-bribing-company-employees.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/BribingCompanyEmployeesCrime.lean) · [映射分片](../../mapping/criminal/criminal-bribing-company-employees.md)

《刑法》第164条规定：为谋取不正当利益，给予公司、企业或者其他单位的工作人员以财物，数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大的，处三年以上十年以下有期徒刑，并处罚金。为谋取不正当商业利益，给予外国公职人员或者国际公共组织官员以财物的，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“谋取不正当利益”“谋取不正当商业利益”“公司、企业或者其他单位的工作人员”“外国公职人员或者国际公共组织官员”“数额较大”“数额巨大”“在被追诉前主动交待”的认定，罚金，第三款单位犯罪、第四款被追诉前主动交待的减轻或者免除处罚，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第164条第一款（构成要件）**：为谋取不正当利益 ∧ 给予公司、企业或者其他单位的工作人员以财物 ∧ 数额较大 → 构成要件成立。
- **第164条第一款（两档法定刑）**：构成要件成立且数额未达巨大 → 基本档；构成要件成立且数额巨大 → 加重档；两档互斥。
- **第164条有期徒刑幅度**：基本档三年以下 = 6–36 个月；加重档三年以上十年以下 = 36–120 个月。
- **第164条第二款（构成要件）**：为谋取不正当商业利益 ∧ 给予外国公职人员或者国际公共组织官员以财物 → 依照前款的规定处罚。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且数额巨大未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–120 档 35 个月否定、36 与 120 个月成立、121 个月否定。

## 待法学复核的问题

1. **“谋取不正当利益”“谋取不正当商业利益”**：含义与认定标准。
2. **“公司、企业或者其他单位的工作人员”**：范围。
3. **“数额较大”“数额巨大”**：具体数额标准（司法解释）。
4. **第四款被追诉前主动交待**：减轻或者免除处罚（不在本模型）。

## 范围与验证

- 模型证明的是第164条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BribingCompanyEmployeesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BribingCompanyEmployeesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
