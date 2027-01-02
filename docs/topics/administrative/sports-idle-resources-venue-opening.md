# 闲置资源建设体育场地设施与单位设施开放：体育法第86条

[English](../../en/topics/administrative/sports-idle-resources-venue-opening.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/IdleResourcesAndVenueOpening.lean) · [映射分片](../../mapping/administrative/sports-idle-resources-venue-opening.md)

《体育法》第86条规定：国家鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设用于公民日常健身的体育场地设施，鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：闲置资源范围与单位场地开放的具体认定。

## 模型核到的边界

- **第86条**：鼓励充分合理利用旧厂房、仓库、老旧商业设施等闲置资源建设健身场地设施 ∧ 鼓励和支持机关、学校、企业事业单位场地设施向公众开放。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“闲置资源”**：范围与土地用途限制。
2. **“向公众开放”**：开放要求与安全责任。

## 范围与验证

- 模型证明的是第86条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Sports/IdleResourcesAndVenueOpening.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
