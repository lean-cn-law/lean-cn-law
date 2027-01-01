# 用养结合与保护效果导向的激励政策：黑土地保护法第23条

[English](../../en/topics/ecology/black-soil-incentive-policy.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/IncentivePolicy.lean) · [映射分片](../../mapping/ecology/black-soil-incentive-policy.md)

《黑土地保护法》第23条规定国家实行用养结合、保护效果导向的激励政策，并对采取保护治理修复措施的农业生产经营者给予奖励补助。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：激励政策、保护效果、奖励补助及措施的具体认定。

## 模型核到的边界

- **第23条**：用养结合 ∧ 保护效果导向 ∧ 实行激励政策 ∧ 对采取保护和治理修复措施的农业生产经营者按国家规定给予奖励补助。

## 算例与边界

- 四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“用养结合”**：用地与养地结合的具体标准与考核。
2. **“保护效果导向”**：奖励补助与保护效果挂钩的评估方法及资金来源。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.IncentivePolicy`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/IncentivePolicy.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
