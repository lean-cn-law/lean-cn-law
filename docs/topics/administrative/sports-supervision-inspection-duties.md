# 体育监督检查职责：体育法第101条

[English](../../en/topics/administrative/sports-supervision-inspection-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SupervisionInspectionDuties.lean) · [映射分片](../../mapping/administrative/sports-supervision-inspection-duties.md)

《体育法》第101条规定：县级以上人民政府体育行政部门和有关部门应当积极履行监督检查职责，发现违反本法规定行为的，应当及时做出处理。对不属于本部门主管事项的，应当及时书面通知并移交相关部门查处。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：监督检查、处理与移交的具体认定。

## 模型核到的边界

- **第101条**：积极履行监督检查职责 ∧ 发现违法行为及时处理 ∧ 对不属于本部门主管事项及时书面通知并移交。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“不属于本部门主管事项”**：职责划分标准。
2. **“及时”**：处理与移交时限。

## 范围与验证

- 模型证明的是第101条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
