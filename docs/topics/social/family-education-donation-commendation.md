# 捐赠志愿服务与表彰奖励：家庭教育促进法第12条

[English](../../en/topics/social/family-education-donation-commendation.md) · [Lean 模型](../../../CnLaw/Semantics/Social/FamilyEducation/DonationAndCommendation.lean) · [映射分片](../../mapping/social/family-education-donation-commendation.md)

《家庭教育促进法》第12条规定：国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。

## 法源与范围

- 《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）。
- 与既有 `FamilyEducation` 模块不重复。
- 未纳入：捐赠志愿服务、税收优惠条件、突出贡献与表彰奖励的具体认定。

## 模型核到的边界

- **第12条第1款**：鼓励支持捐赠或志愿服务 ∧ 符合条件依法给予税收优惠。
- **第12条第2款**：组织和个人做出突出贡献 ∧ 按照有关规定给予表彰奖励。

## 算例与边界

- 两款分别建模，均为两要件合取。

## 待法学复核的问题

1. **“符合条件”**：税收优惠资格条件。
2. **“突出贡献”**：表彰奖励认定标准。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/FamilyEducation/DonationAndCommendation.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
