# 体育宣传周：体育法第15条

[English](../../en/topics/administrative/sports-publicity-week.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsPublicityWeek.lean) · [映射分片](../../mapping/administrative/sports-publicity-week.md)

《体育法》第15条规定：每年8月8日全民健身日所在周为体育宣传周。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：该周是否包含每年8月8日全民健身日的具体认定。

## 模型核到的边界

- **第15条**：某周为每年8月8日全民健身日所在周 → 该周为体育宣传周；否则不成立。

## 算例与边界

- 指定条款：所在周成立 → 体育宣传周成立；所在周否定 → 否定；未定 → 未定。

## 待法学复核的问题

1. **“所在周”**：周起止日计算标准（自然周起算）。
2. **“全民健身日”**：8月8日的法定依据。

## 范围与验证

- 模型证明的是第15条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
