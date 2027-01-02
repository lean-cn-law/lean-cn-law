# 地方人民政府报告义务：体育法第108条

[English](../../en/topics/administrative/sports-government-report-duty.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/GovernmentReportDuty.lean) · [映射分片](../../mapping/administrative/sports-government-report-duty.md)

《体育法》第108条规定：县级以上地方人民政府每届任期内至少向本级人民代表大会或者其常务委员会报告一次全民健身、青少年和学校体育工作。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：报告对象、频次与事项的具体认定。

## 模型核到的边界

- **第108条**：向本级人大或其常委会报告 ∧ 每届任期内至少一次报告全民健身、青少年和学校体育工作。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“每届任期内至少一次”**：频次计算与任期起止。
2. **“报告”**：报告形式与内容要求。

## 范围与验证

- 模型证明的是第108条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
