# 血站性质、设立审批与条件：献血法第8条

[English](../../en/topics/administrative/blood-donation-station-establishment.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/BloodStationEstablishmentAndConditions.lean) · [映射分片](../../mapping/administrative/blood-donation-station-establishment.md)

《献血法》第8条规定血站是采集、提供临床用血的公益性非营利机构，设立血站向公民采集血液须经国务院或省级卫生行政部门批准，血站应提供安全、卫生、便利条件，设立条件和管理办法由国务院卫生行政部门制定。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 分句建模，共用第8条完整引文。
- 未纳入：血站性质、批准机关、条件及制定事项的具体认定。

## 模型核到的边界

- **第8条第一句**：采集、提供临床用血的机构 ∧ 不以营利为目的的公益性组织。
- **第8条第二句**：设立血站向公民采集血液 ∧ 经国务院或省级卫生行政部门批准。
- **第8条第三句**：为献血者提供各种安全、卫生、便利的条件。
- **第8条第四句**：血站设立条件和管理办法由国务院卫生行政部门制定。

## 算例与边界

- 第一、二句为两要件合取；第三、四句为单一要件。
- 全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“不以营利为目的的公益性组织”**：血站法人性质。
2. **“省、自治区、直辖市人民政府卫生行政部门”**：批准权限划分。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationEstablishmentAndConditions.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
