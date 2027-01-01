# 非法占用或损毁农田基础设施的处罚：黑土地保护法第30条

[English](../../en/topics/ecology/black-soil-farmland-infrastructure-penalty.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/FarmlandInfrastructurePenalty.lean) · [映射分片](../../mapping/ecology/black-soil-farmland-infrastructure-penalty.md)

《黑土地保护法》第30条规定非法占用或损毁黑土地农田基础设施的，责令停止违法行为、限期恢复原状，并处恢复费用一倍以上三倍以下罚款。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：非法占用或损毁、责令、恢复原状及恢复费用的具体认定。

## 模型核到的边界

- **第30条**：非法占用或损毁时，责令停止违法行为 ∧ 限期恢复原状 ∧ 罚款在恢复费用 1–3 倍之间（精确 Nat）。

## 算例与边界

- 恢复费用 100 元，罚款 100、200、300 元成立；99、301 元否定。
- 恢复费用 50 元，罚款 50、150 元成立；200 元否定。
- 条件不成立视为未触发而成立；责令停止或恢复原状否定时否定。

## 待法学复核的问题

1. **“一倍以上三倍以下”**：罚款计算基数及是否包括恢复费用本身。
2. **责令停止与恢复原状**：与行政强制法代履行及费用承担衔接。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.FarmlandInfrastructurePenalty`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/FarmlandInfrastructurePenalty.lean --check-downstream`：生成 19 个候选（19 有效、0 无效），拦截 19/19，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
