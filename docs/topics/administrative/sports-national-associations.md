# 全国性单项体育协会：体育法第65条

[English](../../en/topics/administrative/sports-national-associations.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/NationalSportsAssociations.lean) · [映射分片](../../mapping/administrative/sports-national-associations.md)

《体育法》第65条规定：全国性单项体育协会是依法登记的体育社会组织，代表中国参加相应的国际单项体育组织，根据章程加入中华全国体育总会、派代表担任中国奥林匹克委员会委员。全国性单项体育协会负责相应项目的普及与提高，制定相应项目技术规范、竞赛规则、团体标准，规范体育赛事活动。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：登记、国际代表、章程入会、普及提高与规范制定的具体认定。

## 模型核到的边界

- **第65条**：依法登记体育社会组织 ∧ 代表中国参加国际单项体育组织 ∧ 依章程加入体育总会并任奥委会委员 ∧ 负责项目普及提高 ∧ 制定技术规范竞赛规则团体标准 ∧ 规范赛事活动。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“根据章程加入”**：协会自治与强制入会。
2. **“团体标准”**：标准效力与制定程序。

## 范围与验证

- 模型证明的是第65条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
