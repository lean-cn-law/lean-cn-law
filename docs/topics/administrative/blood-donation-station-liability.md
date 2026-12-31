# 血站提供不符合标准血液的法律责任：献血法第21条

[English](../../en/topics/administrative/blood-donation-station-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/BloodStationLiability.lean) · [映射分片](../../mapping/administrative/blood-donation-station-liability.md)

《献血法》第21条规定血站违反本法向医疗机构提供不符合国家规定标准血液的责令改正、情节严重时的限期整顿与行政处分及构成犯罪时的刑事责任。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 分句建模，共用第21条完整引文。
- 未纳入：违法行为、血液标准、情节严重、传播危险、行政处分与刑事责任的具体认定。

## 模型核到的边界

- **一般责任**：血站违法 ∧ 提供不符合标准血液 ∧ 县级以上卫生行政部门责令改正。
- **情节严重**：违法提供 ∧ 情节严重造成传播或者有传播严重危险 ∧ 限期整顿 ∧ 行政处分。
- **刑事责任**：违法提供 ∧ 情节严重 ∧ 构成犯罪 ∧ 依法追究刑事责任。

## 算例与边界

- 各合取要件全部成立时成立；任一否定时否定；部分未定时未定。

## 待法学复核的问题

1. **“不符合国家规定标准的血液”**：标准范围与检测认定。
2. **“直接负责的主管人员和其他直接责任人员”**：责任主体认定。
3. **“构成犯罪”**：与刑法相关罪名的衔接。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
