# 卫生行政部门及其工作人员玩忽职守的责任：献血法第23条

[English](../../en/topics/administrative/blood-donation-supervision-dereliction.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/SupervisionDerelictionLiability.lean) · [映射分片](../../mapping/administrative/blood-donation-supervision-dereliction.md)

《献血法》第23条规定卫生行政部门及其工作人员在献血、用血的监督管理工作中玩忽职守，造成严重后果，构成犯罪的依法追究刑事责任，尚不构成犯罪的依法给予行政处分。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 分句建模，共用第23条完整引文。
- 未纳入：主体身份、玩忽职守、严重后果、构成犯罪及行政处分的具体认定。

## 模型核到的边界

- **刑事责任**：卫生行政部门及其工作人员 ∧ 玩忽职守 ∧ 造成严重后果 ∧ 构成犯罪 ∧ 依法追究刑事责任。
- **行政处分**：卫生行政部门及其工作人员 ∧ 玩忽职守 ∧ 造成严重后果 ∧ 尚不构成犯罪 ∧ 依法给予行政处分。

## 算例与边界

- 各合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“监督管理工作中玩忽职守”**：职责范围与过错程度。
2. **“严重后果”**：认定标准。
3. **“尚不构成犯罪”**：与刑事犯罪的界分。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionDerelictionLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
