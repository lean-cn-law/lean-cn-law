# 运动员注册与交流：体育法第45条

[English](../../en/topics/administrative/sports-athlete-registration-transfer.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AthleteRegistrationAndTransfer.lean) · [映射分片](../../mapping/administrative/sports-athlete-registration-transfer.md)

《体育法》第45条规定：国家依法保障运动员选择注册与交流的权利。运动员可以参加单项体育协会的注册，并按照有关规定进行交流。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：选择注册与交流权及注册交流规则的具体认定。

## 模型核到的边界

- **第45条**：国家依法保障运动员选择注册与交流的权利 ∧ 运动员可以参加单项体育协会注册并按照有关规定进行交流。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“选择注册与交流的权利”**：权利限制与协会自治边界。
2. **“按照有关规定进行交流”**：规定层级与范围。

## 范围与验证

- 模型证明的是第45条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
