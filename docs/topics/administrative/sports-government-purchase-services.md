# 政府购买公共体育服务：体育法第80条

[English](../../en/topics/administrative/sports-government-purchase-services.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/GovernmentPurchaseServices.lean) · [映射分片](../../mapping/administrative/sports-government-purchase-services.md)

《体育法》第80条规定：国家支持通过政府购买服务的方式提供公共体育服务，提高公共体育服务水平。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：政府购买服务方式与公共体育服务水平的具体认定。

## 模型核到的边界

- **第80条**：国家支持通过政府购买服务的方式提供公共体育服务 ∧ 提高公共体育服务水平。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“政府购买服务”**：购买范围与绩效评价。
2. **“公共体育服务水平”**：衡量指标。

## 范围与验证

- 模型证明的是第80条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
