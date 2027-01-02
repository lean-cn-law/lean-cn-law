# 体育组织违法责任：体育法第110条

[English](../../en/topics/administrative/sports-organization-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsOrganizationLiability.lean) · [映射分片](../../mapping/administrative/sports-organization-liability.md)

《体育法》第110条规定：体育组织违反本法规定的，由相关部门责令改正，给予警告，对负有责任的领导人员和直接责任人员依法给予处分；可以限期停止活动，并可责令撤换直接负责的主管人员；情节严重的，予以撤销登记。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：裁量措施（限期停止活动、撤换直接负责的主管人员）与严重情节撤销登记的适用认定。

## 模型核到的边界

- **第110条**：体育组织违反本法规定 ∧ 相关部门责令改正 ∧ 给予警告 ∧ 对责任人员依法给予处分。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“可以限期停止活动”**：裁量基准与期限。
2. **“情节严重的，予以撤销登记”**：严重情节认定标准。

## 范围与验证

- 模型证明的是第110条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
