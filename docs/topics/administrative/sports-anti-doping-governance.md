# 反兴奋剂制度与综合治理：体育法第54条

[English](../../en/topics/administrative/sports-anti-doping-governance.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AntiDopingSystemAndGovernance.lean) · [映射分片](../../mapping/administrative/sports-anti-doping-governance.md)

《体育法》第54条规定：国家建立健全反兴奋剂制度。县级以上人民政府体育行政部门会同卫生健康、教育、公安、工信、商务、药品监管、交通运输、海关、农业、市场监管等部门，对兴奋剂问题实施综合治理。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：反兴奋剂制度与综合治理的具体认定。

## 模型核到的边界

- **第54条**：国家建立健全反兴奋剂制度 ∧ 县级以上人民政府体育行政部门会同有关部门对兴奋剂问题实施综合治理。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“综合治理”**：各部门职责分工。
2. **“反兴奋剂制度”**：制度体系构成。

## 范围与验证

- 模型证明的是第54条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
