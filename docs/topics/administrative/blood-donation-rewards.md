# 对献血成绩显著单位与个人的奖励：献血法第17条

[English](../../en/topics/administrative/blood-donation-rewards.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/RewardsForDonation.lean) · [映射分片](../../mapping/administrative/blood-donation-rewards.md)

《献血法》第17条规定各级人民政府和红十字会对积极参加献血和在献血工作中做出显著成绩的单位和个人，给予奖励。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 与既有 `BloodDonation` 模块不重复。
- 未纳入：奖励对象资格、显著成绩及奖励主体的具体认定。

## 模型核到的边界

- **第17条**：符合条件的单位和个人 ∧ 各级人民政府和红十字会给予奖励。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“积极参加献血”与“显著成绩”**：评定标准。
2. **“给予奖励”**：奖励形式与程序。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/RewardsForDonation.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
