# 兴奋剂目录：体育法第56条

[English](../../en/topics/administrative/sports-doping-list.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/DopingList.lean) · [映射分片](../../mapping/administrative/sports-doping-list.md)

《体育法》第56条规定：国务院体育行政部门会同国务院药品监管、卫生健康、商务、海关等部门制定、公布兴奋剂目录，并动态调整。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：兴奋剂目录内容与动态调整方式的具体认定。

## 模型核到的边界

- **第56条**：国务院体育行政部门会同有关部门制定、公布兴奋剂目录 ∧ 动态调整。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“兴奋剂目录”**：目录编制程序与公布平台。
2. **“动态调整”**：调整周期与溯及力。

## 范围与验证

- 模型证明的是第56条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.DopingList`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingList.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
