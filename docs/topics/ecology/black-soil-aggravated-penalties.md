# 造成污染、水土流失的从重处罚：黑土地保护法第35条

[English](../../en/topics/ecology/black-soil-aggravated-penalties.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/AggravatedPenalties.lean) · [映射分片](../../mapping/ecology/black-soil-aggravated-penalties.md)

《黑土地保护法》第35条规定造成黑土地污染、水土流失的，分别依照污染防治、水土保持等有关法律法规从重处罚。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：黑土地污染、水土流失及适用法律法规的具体认定。

## 模型核到的边界

- **第35条**：造成黑土地污染的按污染防治等法规从重处罚 ∧ 造成水土流失的按水土保持等法规从重处罚。

## 算例与边界

- 条件不成立视为未触发而成立；条件成立且从重处罚时成立；条件成立而未从重处罚时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“从重处罚”**：与行政处罚法从重处罚情形及罚款幅度的衔接。
2. **“分别依照”**：同时造成污染和水土流失时是否并罚及法条竞合处理。

## 范围与验证

- 模型证明的是第35条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.AggravatedPenalties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AggravatedPenalties.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
