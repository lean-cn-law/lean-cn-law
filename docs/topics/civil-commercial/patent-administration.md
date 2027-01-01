# 专利行政管理职责：专利法第3条

[English](../../en/topics/civil-commercial/patent-administration.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministration.lean) · [映射分片](../../mapping/civil-commercial/patent-administration.md)

《专利法》第3条分两款规定国务院专利行政部门的全国职责与省级管理部门的区域内职责。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：职责行使、受理审查与授权行为及行政区域范围的具体认定。

## 模型核到的边界

- **第3条第1款**：国务院专利行政部门管理全国专利工作 ∧ 统一受理和审查专利申请 ∧ 依法授予专利权。
- **第3条第2款**：省级人民政府管理专利工作的部门负责专利管理工作 ∧ 职责限于本行政区域内。

## 算例与边界

- 第1款三项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“管理全国的专利工作”**：与地方管理部门的权限划分及信息共享。
2. **“本行政区域内”**：跨区域专利违法行为管辖及指定管辖。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministration.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
