# 体育产业统计：体育法第76条

[English](../../en/topics/administrative/sports-industry-statistics.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryStatistics.lean) · [映射分片](../../mapping/administrative/sports-industry-statistics.md)

《体育法》第76条规定：国家完善体育产业统计体系，开展体育产业统计监测，定期发布体育产业数据。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：统计体系、统计监测与定期发布的具体认定。

## 模型核到的边界

- **第76条**：完善体育产业统计体系 ∧ 开展体育产业统计监测 ∧ 定期发布体育产业数据。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“体育产业统计体系”**：统计口径与指标。
2. **“定期发布”**：发布频次与平台。

## 范围与验证

- 模型证明的是第76条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
