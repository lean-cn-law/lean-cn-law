# 全民健身计划与工作协调机制：体育法第18条

[English](../../en/topics/administrative/sports-national-fitness-plan.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/NationalFitnessPlan.lean) · [映射分片](../../mapping/administrative/sports-national-fitness-plan.md)

《体育法》第18条规定：国家推行全民健身计划，制定和实施体育锻炼标准，定期开展公民体质监测和全民健身活动状况调查，开展科学健身指导工作。国家建立全民健身工作协调机制。县级以上人民政府应当定期组织有关部门对全民健身计划实施情况进行评估，并将评估情况向社会公开。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：体育锻炼标准、体质监测、评估与公开的具体认定。

## 模型核到的边界

- **第18条**：推行全民健身计划 ∧ 制定和实施体育锻炼标准 ∧ 定期开展公民体质监测和全民健身活动状况调查 ∧ 开展科学健身指导工作 ∧ 建立全民健身工作协调机制 ∧ 县级以上人民政府定期组织评估 ∧ 将评估情况向社会公开。

## 算例与边界

- 七要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“体育锻炼标准”**：制定主体与标准类型。
2. **“向社会公开”**：公开范围与时限。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
