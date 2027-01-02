# 体育项目管理制度：体育法第104条

[English](../../en/topics/administrative/sports-item-management.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsItemManagement.lean) · [映射分片](../../mapping/administrative/sports-item-management.md)

《体育法》第104条规定：国家建立体育项目管理制度，新设体育项目由国务院体育行政部门认定。体育项目目录每四年公布一次。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：项目管理制度、认定主体与目录公布周期的具体认定。

## 模型核到的边界

- **第104条**：国家建立体育项目管理制度 ∧ 新设体育项目由国务院体育行政部门认定 ∧ 体育项目目录每四年公布一次。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“每四年公布一次”**：起算点与逾期后果。
2. **“新设体育项目”**：认定标准。

## 范围与验证

- 模型证明的是第104条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsItemManagement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsItemManagement.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
