# 体育行政管理体制：体育法第4条

[English](../../en/topics/administrative/sports-administration.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/Administration.lean) · [映射分片](../../mapping/administrative/sports-administration.md)

《体育法》第4条规定：国务院体育行政部门主管全国体育工作。国务院其他有关部门在各自的职责范围内管理相关体育工作。县级以上地方人民政府体育行政部门主管本行政区域内的体育工作。县级以上地方人民政府其他有关部门在各自的职责范围内管理相关体育工作。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各部门职责范围及主管、管理关系的具体认定。

## 模型核到的边界

- **第4条**：国务院体育行政部门主管全国体育工作 ∧ 国务院其他有关部门管理相关体育工作 ∧ 县级以上地方体育行政部门主管本行政区域体育工作 ∧ 县级以上地方其他有关部门管理相关体育工作。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“各自的职责范围内”**：职责边界。
2. **“主管”与“管理”**：权限区分。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.Administration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Administration.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
